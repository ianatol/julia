// This file is a part of Julia. License is MIT: https://julialang.org/license

// The ownership heap. See gc-own.h for an overview.

#include "gc-own.h"
#include "gc-alloc-profiler.h"
#include "julia_atomics.h"
#include "julia_gcext.h"
#include "julia_assert.h"
#include "threading.h"
#ifndef _OS_WINDOWS_
#include <sys/resource.h>
#endif
#ifdef _COMPILER_MSAN_ENABLED_
#include <sanitizer/msan_interface.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

// JULIA_OWN_DEBUG: poison what is dropped, and never reuse it
static int own_debug = 0;
// JULIA_OWN_PROFILE: the file to write the leak profile to, or NULL
static const char *own_profile_path = NULL;
static int64_t own_profile_interval = 256 * 1024;
#define OWN_POISON 0xDB

// The counters of the counted allocators on a thread without a `ptls` (a foreign thread,
// or any thread before the runtime is up)
static jl_thread_gc_num_common_t foreign_gc_num;
static _Atomic(int64_t) foreign_counted_allocd;

// Add to a counter that only this thread writes
#define own_count(counter, n) \
    jl_atomic_store_relaxed(&(counter), jl_atomic_load_relaxed(&(counter)) + (n))

static uint64_t max_total_memory = (uint64_t)2 * 1024 * 1024 * 1024 * 1024 * 1024;

// Heap size limit

static void own_check_hard_limit(size_t sz) JL_NOTSAFEPOINT
{
    if (__likely(jl_options.hard_heap_limit == 0))
        return;
    if ((uint64_t)jl_own_live_bytes() + sz > jl_options.hard_heap_limit) {
        // Can't use `jl_errorf` here, because it will try to allocate memory
        // and we are already at the hard limit.
        jl_safe_printf("Heap size exceeded hard limit of %" PRIu64 " bytes.\n",
                       jl_options.hard_heap_limit);
        abort();
    }
}

// Pool pages

// whether a chunk starts at (index << OWN_CHUNK_LG2)
static _Atomic(uint8_t) own_chunk_map[(size_t)1 << (OWN_ADDRESS_BITS - OWN_CHUNK_LG2)];

// `own_heap_lock` protects the allocation of pages, and the batches
static uv_mutex_t own_heap_lock;
static own_chunk_t *own_current_chunk;
static size_t own_next_page = OWN_PAGES_PER_CHUNK;
static own_chunk_t **own_chunks; // all of them
static size_t own_num_chunks;

// Full batches of dropped cells that the thread that dropped them had no more use for, per size
// class. This is how cells get back to a thread that allocates objects for others to drop.
typedef struct {
    _Atomic(size_t) len;
    size_t max;
    jl_taggedvalue_t **items;
} own_batches_t;
static own_batches_t own_batches[JL_GC_N_POOLS];

// The size class of the page that `o` is a cell of, or `OWN_NO_POOL`
STATIC_INLINE int own_pool_of(void *o) JL_NOTSAFEPOINT
{
    uintptr_t p = (uintptr_t)o;
    size_t chunk = p >> OWN_CHUNK_LG2;
    if (chunk >= sizeof(own_chunk_map) || !jl_atomic_load_relaxed(&own_chunk_map[chunk]))
        return OWN_NO_POOL;
    own_chunk_t *c = (own_chunk_t*)(p & ~(uintptr_t)(OWN_CHUNK_SZ - 1));
    return jl_atomic_load_relaxed(&c->pool[(p & (OWN_CHUNK_SZ - 1)) >> OWN_PAGE_LG2]);
}

STATIC_INLINE char *own_page_data(void *p) JL_NOTSAFEPOINT
{
    return (char*)((uintptr_t)p & ~(uintptr_t)(OWN_PAGE_SZ - 1));
}

#ifndef MAP_NORESERVE // not defined in POSIX, FreeBSD, etc.
#define MAP_NORESERVE (0)
#endif

// Map a zeroed chunk. The pages of it only take up memory once they are touched.
static own_chunk_t *own_alloc_chunk(void) JL_NOTSAFEPOINT
{
    char *data;
#ifdef _OS_WINDOWS_
    char *mem = (char*)VirtualAlloc(NULL, 2 * OWN_CHUNK_SZ, MEM_RESERVE, PAGE_READWRITE);
    if (mem == NULL)
        return NULL;
    data = (char*)LLT_ALIGN((uintptr_t)mem, OWN_CHUNK_SZ);
    if (VirtualAlloc(data, OWN_CHUNK_SZ, MEM_COMMIT, PAGE_READWRITE) == NULL) {
        VirtualFree(mem, 0, MEM_RELEASE);
        return NULL;
    }
#else
    char *mem = (char*)mmap(0, 2 * OWN_CHUNK_SZ, PROT_READ | PROT_WRITE,
                            MAP_NORESERVE | MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED)
        return NULL;
    data = (char*)LLT_ALIGN((uintptr_t)mem, OWN_CHUNK_SZ);
    if (data != mem)
        munmap(mem, data - mem);
    munmap(data + OWN_CHUNK_SZ, OWN_CHUNK_SZ - (data - mem));
#endif
    if (((uintptr_t)data >> OWN_CHUNK_LG2) >= sizeof(own_chunk_map)) {
        jl_safe_printf("FATAL: heap memory outside of the supported address range\n");
        abort();
    }
    own_chunk_t *c = (own_chunk_t*)data;
    memset((void*)c->pool, OWN_NO_POOL, sizeof(c->pool));
    own_chunks = (own_chunk_t**)realloc_s(own_chunks, (own_num_chunks + 1) * sizeof(own_chunk_t*));
    own_chunks[own_num_chunks++] = c;
    jl_atomic_store_release(&own_chunk_map[(uintptr_t)data >> OWN_CHUNK_LG2], 1);
    return c;
}

// Get the cells of a new page, or NULL if there is no memory
static jl_taggedvalue_t *own_alloc_page(int pool) JL_NOTSAFEPOINT
{
    char *page = NULL;
    uv_mutex_lock(&own_heap_lock);
    if (own_next_page == OWN_PAGES_PER_CHUNK) {
        own_chunk_t *c = own_alloc_chunk();
        if (c != NULL) {
            own_current_chunk = c;
            own_next_page = 1;
        }
    }
    if (own_next_page < OWN_PAGES_PER_CHUNK) {
        jl_atomic_store_relaxed(&own_current_chunk->pool[own_next_page], pool);
        page = (char*)own_current_chunk + own_next_page * OWN_PAGE_SZ;
        own_next_page++;
    }
    uv_mutex_unlock(&own_heap_lock);
    return page == NULL ? NULL : (jl_taggedvalue_t*)(page + OWN_PAGE_OFFSET);
}

// Free cells

STATIC_INLINE uintptr_t own_encode_freed(jl_taggedvalue_t *next) JL_NOTSAFEPOINT
{
    // the address of an object is at least 8-byte aligned, that of a cell may not be
    return (next == NULL ? 0 : (uintptr_t)jl_valueof(next)) | OWN_FREED;
}

STATIC_INLINE jl_taggedvalue_t *own_decode_freed(uintptr_t header) JL_NOTSAFEPOINT
{
    assert(own_header_is_freed(header) && "dropped memory was written to");
    jl_value_t *next = (jl_value_t*)(header & ~(uintptr_t)OWN_STATE_MASK);
    return next == NULL ? NULL : jl_astaggedvalue(next);
}

static void own_batch_push(int pool, jl_taggedvalue_t *cells) JL_NOTSAFEPOINT
{
    uv_mutex_lock(&own_heap_lock);
    own_batches_t *b = &own_batches[pool];
    size_t len = jl_atomic_load_relaxed(&b->len);
    if (len == b->max) {
        b->max = len == 0 ? 16 : 2 * len;
        b->items = (jl_taggedvalue_t**)realloc_s(b->items, b->max * sizeof(jl_taggedvalue_t*));
    }
    b->items[len] = cells;
    jl_atomic_store_relaxed(&b->len, len + 1);
    uv_mutex_unlock(&own_heap_lock);
}

static jl_taggedvalue_t *own_batch_pop(int pool) JL_NOTSAFEPOINT
{
    own_batches_t *b = &own_batches[pool];
    if (jl_atomic_load_relaxed(&b->len) == 0)
        return NULL;
    jl_taggedvalue_t *cells = NULL;
    uv_mutex_lock(&own_heap_lock);
    size_t len = jl_atomic_load_relaxed(&b->len);
    if (len != 0) {
        cells = b->items[len - 1];
        jl_atomic_store_relaxed(&b->len, len - 1);
    }
    uv_mutex_unlock(&own_heap_lock);
    return cells;
}

STATIC_INLINE void own_cell_push(jl_ptls_t ptls, int pool, jl_taggedvalue_t *o) JL_NOTSAFEPOINT
{
    jl_gc_pool_t *p = &ptls->gc_tls.heap.norm_pools[pool];
    if (__unlikely(p->nfree >= p->batch)) {
        if (p->spare != NULL)
            own_batch_push(pool, p->spare);
        p->spare = p->freelist;
        p->freelist = NULL;
        p->nfree = 0;
    }
    jl_atomic_store_relaxed((_Atomic(uintptr_t)*)&o->header, own_encode_freed(p->freelist));
    p->freelist = o;
    p->nfree++;
}

// Leak profile: samples

typedef struct {
    jl_value_t *v; // in the pools or a big object
    size_t bytes; // that this sample stands for
    size_t bt_start;
    size_t bt_size;
} own_sample_t;

#define OWN_SAMPLE_FRAMES 100

static uv_mutex_t own_profile_lock; // for all below, and for `own_bigvals`
static own_sample_t *own_samples;
static size_t own_num_samples, own_max_samples;
static jl_bt_element_t *own_sample_bt;
static size_t own_sample_bt_len, own_sample_bt_max;
// With JULIA_OWN_PROFILE or JULIA_OWN_DEBUG, a list of the big objects
static bigval_t *own_bigvals;

static NOINLINE void own_profile_sample(jl_ptls_t ptls, jl_value_t *v, size_t sz) JL_NOTSAFEPOINT
{
    int64_t countdown = ptls->gc_tls.sample_countdown;
    size_t bytes = 0;
    while (countdown <= 0) {
        countdown += own_profile_interval;
        bytes += own_profile_interval;
    }
    ptls->gc_tls.sample_countdown = countdown;
    int last_errno = errno;
    uv_mutex_lock(&own_profile_lock);
    if (own_sample_bt_len + OWN_SAMPLE_FRAMES + 1 > own_sample_bt_max) {
        own_sample_bt_max = 2 * own_sample_bt_max + 1024 * OWN_SAMPLE_FRAMES;
        own_sample_bt = (jl_bt_element_t*)realloc_s(own_sample_bt, own_sample_bt_max * sizeof(jl_bt_element_t));
    }
    size_t n = rec_backtrace(own_sample_bt + own_sample_bt_len, OWN_SAMPLE_FRAMES, 1);
    if (own_num_samples == own_max_samples) {
        own_max_samples = 2 * own_max_samples + 1024;
        own_samples = (own_sample_t*)realloc_s(own_samples, own_max_samples * sizeof(own_sample_t));
    }
    own_sample_t s = {v, bytes, own_sample_bt_len, n};
    own_samples[own_num_samples++] = s;
    own_sample_bt_len += n;
    uv_mutex_unlock(&own_profile_lock);
    errno = last_errno;
}

STATIC_INLINE void own_maybe_sample(jl_ptls_t ptls, jl_value_t *v, size_t sz) JL_NOTSAFEPOINT
{
    if (__likely(own_profile_path == NULL))
        return;
    if ((ptls->gc_tls.sample_countdown -= sz) <= 0)
        own_profile_sample(ptls, v, sz);
}

// Allocation

// There is never a collection to wait for, but the thread may have been asked to stop
STATIC_INLINE void own_alloc_safepoint(jl_ptls_t ptls) JL_CANSAFEPOINT
{
    assert(jl_atomic_load_relaxed(&ptls->gc_state) == JL_GC_STATE_UNSAFE);
    jl_gc_safepoint_(ptls);
}

static NOINLINE jl_taggedvalue_t *own_small_alloc_slow(jl_ptls_t ptls, jl_gc_pool_t *p) JL_CANSAFEPOINT
{
    assert(p->freelist == NULL);
    int pool = p - ptls->gc_tls.heap.norm_pools;
    // first use what was dropped here, then what was dropped elsewhere, then new memory
    jl_taggedvalue_t *o = p->spare;
    if (o != NULL)
        p->spare = NULL;
    else
        o = own_batch_pop(pool);
    if (o != NULL) {
        p->freelist = own_decode_freed(o->header);
        p->nfree = p->batch - 1;
        return o;
    }
    p->nfree = 0;
    o = p->newpages;
    // `o` is at the end of its page when that is used up
    if (o == NULL || own_page_data((char*)o - 1) + OWN_PAGE_SZ < (char*)o + p->osize) {
        int last_errno = errno;
#ifdef _OS_WINDOWS_
        DWORD last_error = GetLastError();
#endif
        own_check_hard_limit(OWN_PAGE_SZ);
        o = own_alloc_page(pool);
#ifdef _OS_WINDOWS_
        SetLastError(last_error);
#endif
        errno = last_errno;
        if (o == NULL)
            jl_throw(jl_memory_exception);
    }
    p->newpages = (jl_taggedvalue_t*)((char*)o + p->osize);
    return o;
}

// Size includes the tag, and the tag is undefined on return
STATIC_INLINE jl_value_t *own_small_alloc(jl_ptls_t ptls, int offset, int osize) JL_CANSAFEPOINT
{
    own_alloc_safepoint(ptls);
    jl_gc_pool_t *p = (jl_gc_pool_t*)((char*)ptls + offset);
    assert(p->osize == osize);
    jl_taggedvalue_t *o = p->freelist;
    if (__likely(o != NULL)) {
        p->freelist = own_decode_freed(o->header);
        p->nfree--;
    }
    else {
        o = own_small_alloc_slow(ptls, p);
    }
    own_count(ptls->gc_tls_common.gc_num.allocd, osize);
    own_count(ptls->gc_tls_common.gc_num.pool_live_bytes, osize);
    own_count(ptls->gc_tls_common.gc_num.poolalloc, 1);
    msan_allocated_memory(o, osize);
    jl_value_t *v = jl_valueof(o);
    own_maybe_sample(ptls, v, osize);
    return v;
}

// Size includes the tag, and the tag is undefined on return
static jl_value_t *own_big_alloc(jl_ptls_t ptls, size_t sz) JL_CANSAFEPOINT
{
    own_alloc_safepoint(ptls);
    size_t offs = offsetof(bigval_t, header);
    assert(sz >= sizeof(jl_taggedvalue_t) && "sz must include tag");
    static_assert(offsetof(bigval_t, header) >= sizeof(void*), "Empty bigval header?");
    static_assert(sizeof(bigval_t) % JL_HEAP_ALIGNMENT == 0, "");
    size_t allocsz = LLT_ALIGN(sz + offs, JL_CACHE_BYTE_ALIGNMENT);
    if (allocsz < sz)  // overflow in adding offs, size was "negative"
        jl_throw(jl_memory_exception);
    int last_errno = errno;
#ifdef _OS_WINDOWS_
    DWORD last_error = GetLastError();
#endif
    own_check_hard_limit(allocsz);
    bigval_t *big = (bigval_t*)malloc_cache_align(allocsz);
    if (big == NULL)
        jl_throw(jl_memory_exception);
    gc_invoke_callbacks(jl_gc_cb_notify_external_alloc_t,
        gc_cblist_notify_external_alloc, (big, allocsz));
#ifdef _OS_WINDOWS_
    SetLastError(last_error);
#endif
    errno = last_errno;
    big->sz = allocsz;
    big->header = 0;
    big->prev = big->next = NULL;
    if (own_profile_path != NULL) {
        uv_mutex_lock(&own_profile_lock);
        big->next = own_bigvals;
        if (own_bigvals != NULL)
            own_bigvals->prev = big;
        own_bigvals = big;
        uv_mutex_unlock(&own_profile_lock);
    }
    own_count(ptls->gc_tls_common.gc_num.allocd, allocsz);
    own_count(ptls->gc_tls_common.gc_num.bigalloc, 1);
    jl_value_t *v = jl_valueof(&big->header);
    own_maybe_sample(ptls, v, allocsz);
    return v;
}

// Called into by LLVM-generated code
JL_DLLEXPORT jl_value_t *jl_gc_small_alloc(jl_ptls_t ptls, int offset, int osize, jl_value_t *type)
{
    jl_value_t *v = own_small_alloc(ptls, offset, osize);
    jl_set_typeof(v, type);
    maybe_record_alloc_to_profile(v, osize, (jl_datatype_t*)type);
    return v;
}

// Called into by LLVM-generated code
JL_DLLEXPORT jl_value_t *jl_gc_big_alloc(jl_ptls_t ptls, size_t sz, jl_value_t *type)
{
    jl_value_t *v = own_big_alloc(ptls, sz);
    jl_set_typeof(v, type);
    maybe_record_alloc_to_profile(v, sz, (jl_datatype_t*)type);
    return v;
}

// Size does NOT include the type tag!!
inline jl_value_t *jl_gc_alloc_(jl_ptls_t ptls, size_t sz, void *ty)
{
    jl_value_t *v;
    const size_t allocsz = sz + sizeof(jl_taggedvalue_t);
    if (sz <= GC_MAX_SZCLASS) {
        int pool = jl_gc_szclass(allocsz);
        jl_gc_pool_t *p = &ptls->gc_tls.heap.norm_pools[pool];
        v = own_small_alloc(ptls, (char*)p - (char*)ptls, jl_gc_sizeclasses[pool]);
    }
    else {
        if (allocsz < sz) // overflow in adding the tag, size was "negative"
            jl_throw(jl_memory_exception);
        v = own_big_alloc(ptls, allocsz);
    }
    jl_set_typeof(v, ty);
    maybe_record_alloc_to_profile(v, sz, (jl_datatype_t*)ty);
    return v;
}

int jl_gc_classify_pools(size_t sz, int *osize)
{
    if (sz > GC_MAX_SZCLASS)
        return -1;
    size_t allocsz = sz + sizeof(jl_taggedvalue_t);
    int klass = jl_gc_szclass(allocsz);
    *osize = jl_gc_sizeclasses[klass];
    return (int)(intptr_t)(&((jl_ptls_t)0)->gc_tls.heap.norm_pools[klass]);
}

JL_DLLEXPORT jl_weakref_t *jl_gc_new_weakref_th(jl_ptls_t ptls, jl_value_t *value)
{
    // `value` cannot be found dead, so the reference will never be cleared
    own_pin(value);
    jl_weakref_t *wr = (jl_weakref_t*)jl_gc_alloc(ptls, sizeof(void*), jl_weakref_type);
    jl_atomic_store_relaxed(&wr->value, value);
    return wr;
}

// The data of large `Memory` objects

// with `flags`, a large block may start past its allocation, see `jl_gc_malloc_genericmemory_data`
static void *own_managed_malloc(size_t sz, int *flags) JL_CANSAFEPOINT
{
    jl_ptls_t ptls = jl_current_task->ptls;
    own_alloc_safepoint(ptls);
    size_t allocsz = LLT_ALIGN(sz, JL_CACHE_BYTE_ALIGNMENT);
    if (allocsz < sz)  // overflow in adding offs, size was "negative"
        jl_throw(jl_memory_exception);

    int last_errno = errno;
#ifdef _OS_WINDOWS_
    DWORD last_error = GetLastError();
#endif
    own_check_hard_limit(allocsz);
    size_t offs = 0;
    void *b = NULL;
#ifdef MADV_HUGEPAGE
    if (allocsz >= 1u<<18u) {
        if (flags != NULL) {
            // stagger the start so that equal-size buffers do not share their low address bits
            // an odd number of cache lines visits every offset in the page
            // the thread id keeps threads that allocate in step apart
            size_t n = ptls->gc_tls_common.heap.large_malloc_count++ + (size_t)ptls->tid;
            offs = (n * 17 * JL_CACHE_BYTE_ALIGNMENT) & (jl_getpagesize() - 1);
            if (allocsz + offs < allocsz)
                jl_throw(jl_memory_exception);
        }
        b = malloc_page_align(allocsz + offs);
        if (b != NULL && jl_hugepage_size > 0) {
            // decided on the size without the offset, so that it does not depend on the offset
            size_t leftover = jl_hugepage_size - (allocsz % jl_hugepage_size);
            if ((leftover <= allocsz / 4) || (leftover == jl_hugepage_size))  // limit fragmentation
                madvise(b, allocsz + offs, MADV_HUGEPAGE);
        }
    }
    else
#endif
    {
        b = malloc_cache_align(allocsz);
    }
    if (b == NULL)
        jl_throw(jl_memory_exception);

    // must match what `own_free_memory_data` counts
    size_t usable = memory_block_usable_size(b, 1);
    own_count(ptls->gc_tls_common.gc_num.allocd, usable);
    own_count(ptls->gc_tls_common.gc_num.malloc, 1);
    // The leak profile has no use for a sample of the data. If it is due for one, then it will
    // take the next object, which is the owner.
    ptls->gc_tls.sample_countdown -= usable;
#ifdef _OS_WINDOWS_
    SetLastError(last_error);
#endif
    errno = last_errno;
    // jl_gc_managed_malloc is currently always used for allocating array buffers.
    maybe_record_alloc_to_profile((jl_value_t*)b, sz, (jl_datatype_t*)jl_buff_tag);
    if (flags != NULL)
        *flags = GC_MALLOCD_ALIGNED | (offs ? GC_MALLOCD_OFFSET : 0);
    return (char*)b + offs;
}

JL_DLLEXPORT void *jl_gc_managed_malloc(size_t sz)
{
    return own_managed_malloc(sz, NULL);
}

void *jl_gc_malloc_genericmemory_data(size_t sz, int *flags)
{
    return own_managed_malloc(sz, flags);
}

// Remember how to free the data of `m`, a new object
void jl_gc_track_malloced_genericmemory(jl_ptls_t ptls, jl_genericmemory_t *m, int flags) JL_NOTSAFEPOINT
{
    int state = flags & GC_MALLOCD_OFFSET ? OWN_DATA_OFFSET : 0;
    if (!(flags & GC_MALLOCD_ALIGNED)) {
        assert(state == 0);
        state = OWN_DATA_LIBC;
    }
    jl_astaggedvalue(m)->header |= state;
}

// The start of the allocation that holds the data of `m`, which has the header `header`
STATIC_INLINE void *own_memory_data_base(jl_genericmemory_t *m, uintptr_t header) JL_NOTSAFEPOINT
{
    assert(jl_genericmemory_how(m) == JL_GENERICMEMORY_GCMANAGED);
    if (header & OWN_DATA_OFFSET)
        return (void*)((uintptr_t)m->ptr & ~(uintptr_t)(jl_getpagesize() - 1));
    return m->ptr;
}

// Drops

static void JL_NORETURN own_double_drop(jl_value_t *v) JL_NOTSAFEPOINT
{
    jl_safe_printf("FATAL: ownership violation: the object at %p was already dropped\n", (void*)v);
    abort();
}

void own_pin(jl_value_t *v)
{
    if (v == NULL)
        return;
    uintptr_t header = own_header_load(v);
    if (own_header_is_freed(header))
        own_double_drop(v); // or rather, a use after a drop
    if (header & GC_PERM)
        return;
    jl_atomic_fetch_or_relaxed((_Atomic(uintptr_t)*)&jl_astaggedvalue(v)->header, OWN_PINNED);
}

// Objects of these types are linked into structures of the runtime that do not own them
static int own_type_is_droppable(jl_datatype_t *dt) JL_NOTSAFEPOINT
{
    if (dt == jl_typename_type || dt == jl_method_type || dt == jl_method_instance_type ||
        dt == jl_code_instance_type || dt == jl_methtable_type || dt == jl_methcache_type ||
        dt == jl_typemap_entry_type || dt == jl_typemap_level_type || dt == jl_binding_type ||
        dt == jl_binding_partition_type || dt == jl_globalref_type ||
        dt == jl_cancel_source_type || dt == jl_wait_entry_type)
        return 0;
    // its sweep function may expect a collection, and it may be larger than its type says
    if (dt->layout == NULL || jl_is_foreign_type(dt))
        return 0;
    return 1;
}

// Whether `v` can be freed. Otherwise, the drop has no effect.
STATIC_INLINE int own_is_droppable(jl_value_t *v) JL_NOTSAFEPOINT
{
    if (v == NULL)
        return 0;
    uintptr_t header = own_header_load(v);
    if (__unlikely(own_header_is_freed(header)))
        own_double_drop(v);
    if (header & (GC_PERM | OWN_PINNED))
        return 0;
    uintptr_t tag = header & ~(uintptr_t)15;
    // types, tasks, modules, and other objects whose layout is up to the runtime
    if (tag < (uintptr_t)jl_max_tags << 4 || tag == jl_buff_tag)
        return 0;
    jl_datatype_t *dt = (jl_datatype_t*)tag;
    assert(jl_is_datatype(dt));
    // singletons, notably the empty `Memory`
    if (dt->instance == v || v == jl_an_empty_vec_any)
        return 0;
    return own_type_is_droppable(dt);
}

// Free the data that `m` owns, if any, and return the size of it
static size_t own_free_memory_data(jl_genericmemory_t *m, uintptr_t header) JL_NOTSAFEPOINT
{
    // JL_GENERICMEMORY_INLINED: the data is part of the object
    // JL_GENERICMEMORY_MALLOCD: despite the name, the data belongs to someone else
    //                           (`unsafe_wrap` with `own = false`)
    // JL_GENERICMEMORY_STRINGOWNED: the data belongs to a `String`
    if (jl_genericmemory_how(m) != JL_GENERICMEMORY_GCMANAGED)
        return 0;
    void *data = own_memory_data_base(m, header);
    int isaligned = !(header & OWN_DATA_LIBC);
    size_t sz = memory_block_usable_size(data, isaligned);
    if (own_debug)
        memset(data, OWN_POISON, sz);
    else if (isaligned)
        jl_free_aligned(data);
    else
        free(data);
    return sz;
}

static void own_free(jl_ptls_t ptls, jl_value_t *v) JL_NOTSAFEPOINT
{
    jl_taggedvalue_t *o = jl_astaggedvalue(v);
    uintptr_t header = own_header_load(v);
    jl_datatype_t *dt = (jl_datatype_t*)(header & ~(uintptr_t)15);
    size_t freed = 0;
    if (dt->name == jl_genericmemory_typename)
        freed += own_free_memory_data((jl_genericmemory_t*)v, header);
    int pool = own_pool_of(o);
    if (pool != OWN_NO_POOL) {
        int osize = jl_gc_sizeclasses[pool];
        assert(((uintptr_t)o - (uintptr_t)own_page_data(o) - OWN_PAGE_OFFSET) % osize == 0);
        freed += osize;
        own_count(ptls->gc_tls_common.gc_num.pool_live_bytes, -osize);
        if (own_debug) {
            memset((void*)o, OWN_POISON, osize);
            memset((void*)&o->header, OWN_POISON, sizeof(o->header));
            o->header = (o->header & ~(uintptr_t)15) | OWN_FREED;
        }
        else {
            own_cell_push(ptls, pool, o);
        }
    }
    else {
        bigval_t *big = (bigval_t*)((char*)o - offsetof(bigval_t, header));
        size_t sz = big->sz;
        freed += sz;
        if (own_profile_path != NULL) {
            uv_mutex_lock(&own_profile_lock);
            if (big->next != NULL)
                big->next->prev = big->prev;
            if (big->prev != NULL)
                big->prev->next = big->next;
            else
                own_bigvals = big->next;
            uv_mutex_unlock(&own_profile_lock);
        }
        if (own_debug) {
            memset(big, OWN_POISON, sz);
            big->header = (big->header & ~(uintptr_t)15) | OWN_FREED;
        }
        else {
            gc_invoke_callbacks(jl_gc_cb_notify_external_free_t,
                gc_cblist_notify_external_free, (big));
            jl_free_aligned(big);
        }
    }
    own_count(ptls->gc_tls.num_dropped, 1);
    own_count(ptls->gc_tls.bytes_dropped, freed);
}

JL_DLLEXPORT void jl_own_drop(jl_value_t *v)
{
    if (own_is_droppable(v))
        own_free(jl_current_task->ptls, v);
}

JL_DLLEXPORT void jl_own_drop_memory(jl_value_t *v)
{
    if (own_is_droppable(v) && jl_is_genericmemory(v))
        own_free(jl_current_task->ptls, v);
}

// Whether a field that is declared as `t` can hold a `Memory`. If in doubt, it can.
static int own_type_can_be_memory(jl_value_t *t) JL_NOTSAFEPOINT
{
    if (jl_is_uniontype(t))
        return own_type_can_be_memory(((jl_uniontype_t*)t)->a) || own_type_can_be_memory(((jl_uniontype_t*)t)->b);
    t = jl_unwrap_unionall(t);
    if (jl_is_uniontype(t))
        return own_type_can_be_memory(t);
    if (!jl_is_datatype(t))
        return 1;
    // `Memory`, or one of its supertypes
    jl_datatype_t *super = (jl_datatype_t*)jl_unwrap_unionall((jl_value_t*)jl_genericmemory_type);
    while (super->name != ((jl_datatype_t*)t)->name) {
        if (super == jl_any_type)
            return 0;
        super = jl_atomic_load_relaxed(&super->super);
    }
    return 1;
}

// Add the distinct `Memory` objects that the fields of the `dt` at `data` refer to directly to `mems`.
//
// This must not even look at the header of anything else: the owner of an object may be dropped
// after the object, and then a field of it still has the address of released memory. That is not
// possible for the fields that can hold a `Memory`, since dropping one of these objects rules out
// a deep drop of the owner (see doc/src/devdocs/borrowck.md).
static size_t own_add_memories(char *data, jl_datatype_t *dt, jl_value_t **mems, size_t nmems) JL_NOTSAFEPOINT
{
    if (dt->types == NULL)
        return nmems;
    size_t nf = jl_svec_len(dt->types);
    for (size_t i = 0; i < nf; i++) {
        jl_value_t *t = jl_svecref(dt->types, i);
        char *slot = data + jl_field_offset(dt, i);
        if (!jl_field_isptr(dt, i)) {
            // an inline union has no references
            if (jl_is_datatype(t) && ((jl_datatype_t*)t)->layout != NULL && ((jl_datatype_t*)t)->layout->npointers > 0)
                nmems = own_add_memories(slot, (jl_datatype_t*)t, mems, nmems);
            continue;
        }
        jl_value_t *fld = *(jl_value_t**)slot;
        if (fld == NULL || !own_type_can_be_memory(t))
            continue;
        if (own_header_is_freed(own_header_load(fld)))
            own_double_drop(fld);
        if (!jl_is_genericmemory(fld))
            continue;
        size_t j = 0;
        while (j < nmems && mems[j] != fld)
            j++;
        if (j == nmems)
            mems[nmems++] = fld;
    }
    return nmems;
}

JL_DLLEXPORT void jl_own_drop_deep(jl_value_t *v)
{
    if (!own_is_droppable(v))
        return;
    jl_ptls_t ptls = jl_current_task->ptls;
    jl_datatype_t *dt = (jl_datatype_t*)jl_typetagof(v);
    // the elements of a `Memory` are not fields
    size_t nptrs = dt->name == jl_genericmemory_typename ? 0 : dt->layout->npointers;
    jl_value_t *stackmems[16];
    jl_value_t **mems = nptrs <= 16 ? stackmems : (jl_value_t**)malloc_s(nptrs * sizeof(jl_value_t*));
    size_t nmems = nptrs == 0 ? 0 : own_add_memories((char*)v, dt, mems, 0);
    own_free(ptls, v);
    for (size_t i = 0; i < nmems; i++) {
        if (own_is_droppable(mems[i]))
            own_free(ptls, mems[i]);
    }
    if (mems != stackmems)
        free(mems);
}

// Counted allocations: those of `malloc` that count as allocations of Julia, but that no drop frees

STATIC_INLINE void own_count_counted(int64_t sz, int isrealloc) JL_NOTSAFEPOINT
{
    jl_task_t *ct = jl_get_current_task();
    jl_thread_gc_num_common_t *num = ct == NULL ? &foreign_gc_num : &ct->ptls->gc_tls_common.gc_num;
    if (sz > 0) {
        jl_atomic_fetch_add_relaxed(&num->allocd, sz);
        jl_atomic_fetch_add_relaxed(ct == NULL ? &foreign_counted_allocd : &ct->ptls->gc_tls.counted_allocd, sz);
    }
    jl_atomic_fetch_add_relaxed(isrealloc ? &num->realloc : &num->malloc, 1);
}

// The sized entry points count the size the caller passes, and avoid looking up the block
void *jl_gc_counted_malloc_(size_t sz, int usable) JL_NOTSAFEPOINT
{
    void *data = malloc(sz);
    if (data != NULL)
        own_count_counted(usable ? memory_block_usable_size(data, 0) : sz, 0);
    return data;
}

void *jl_gc_counted_calloc_(size_t nm, size_t sz, int usable) JL_NOTSAFEPOINT
{
    void *data = calloc(nm, sz);
    if (data != NULL)
        own_count_counted(usable ? memory_block_usable_size(data, 0) : nm * sz, 0);
    return data;
}

void *jl_gc_counted_realloc_(void *p, size_t old, size_t sz, int usable) JL_NOTSAFEPOINT
{
    // Handle freeing explicitly: realloc(p, 0) may free p and return NULL,
    // which must not be mistaken for an allocation failure below.
    int freeing = p != NULL && sz == 0;
    void *data;
    if (freeing) {
        free(p);
        data = NULL;
    }
    else {
        data = realloc(p, sz);
    }
    if (data != NULL || freeing) {
        if (usable)
            sz = data ? memory_block_usable_size(data, 0) : 0;
        own_count_counted((int64_t)sz - (int64_t)old, 1);
    }
    return data;
}

JL_DLLEXPORT void *jl_gc_counted_malloc(size_t sz) JL_NOTSAFEPOINT
{
    return jl_gc_counted_malloc_(sz, 0);
}

JL_DLLEXPORT void *jl_gc_counted_calloc(size_t nm, size_t sz) JL_NOTSAFEPOINT
{
    return jl_gc_counted_calloc_(nm, sz, 0);
}

JL_DLLEXPORT void jl_gc_counted_free_with_size(void *p, size_t sz) JL_NOTSAFEPOINT
{
    free(p);
}

JL_DLLEXPORT void *jl_gc_counted_realloc_with_old_size(void *p, size_t old, size_t sz) JL_NOTSAFEPOINT
{
    return jl_gc_counted_realloc_(p, p ? old : 0, sz, 0);
}

// Permanent allocation

// 2M pool
#define GC_PERM_POOL_SIZE (2 * 1024 * 1024)
// 20k limit for pool allocation. At most 1% fragmentation
#define GC_PERM_POOL_LIMIT (20 * 1024)
static uv_mutex_t gc_perm_lock;
static uintptr_t gc_perm_pool = 0;
static uintptr_t gc_perm_end = 0;

static void *gc_perm_alloc_large(size_t sz, int zero, unsigned align, unsigned offset) JL_NOTSAFEPOINT
{
    // `align` must be power of two
    assert(offset == 0 || offset < align);
    const size_t malloc_align = sizeof(void*) == 8 ? 16 : 4;
    if (align > 1 && (offset != 0 || align > malloc_align))
        sz += align - 1;
    int last_errno = errno;
#ifdef _OS_WINDOWS_
    DWORD last_error = GetLastError();
#endif
    void *base = zero ? calloc(1, sz) : malloc(sz);
    if (base == NULL)
        jl_throw(jl_memory_exception);
#ifdef _OS_WINDOWS_
    SetLastError(last_error);
#endif
    errno = last_errno;
    jl_may_leak(base);
    assert(align > 0);
    return (void*)(LLT_ALIGN((uintptr_t)base + offset, (uintptr_t)align) - offset);
}

STATIC_INLINE void *gc_try_perm_alloc_pool(size_t sz, unsigned align, unsigned offset) JL_NOTSAFEPOINT
{
    uintptr_t pool = LLT_ALIGN(gc_perm_pool + offset, (uintptr_t)align) - offset;
    uintptr_t end = pool + sz;
    if (end > gc_perm_end)
        return NULL;
    gc_perm_pool = end;
    return (void*)jl_assume(pool);
}

// The caller should have acquired `gc_perm_lock`
static void *gc_perm_alloc_nolock(size_t sz, unsigned align, unsigned offset) JL_NOTSAFEPOINT
{
    void *ptr = gc_try_perm_alloc_pool(sz, align, offset);
    if (__likely(ptr))
        return ptr;
    int last_errno = errno;
#ifdef _OS_WINDOWS_
    DWORD last_error = GetLastError();
    void *pool = VirtualAlloc(NULL, GC_PERM_POOL_SIZE, MEM_COMMIT, PAGE_READWRITE);
    SetLastError(last_error);
    errno = last_errno;
    if (__unlikely(pool == NULL))
        return NULL;
#else
    void *pool = mmap(0, GC_PERM_POOL_SIZE, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    errno = last_errno;
    if (__unlikely(pool == MAP_FAILED))
        return NULL;
#endif
    gc_perm_pool = (uintptr_t)pool;
    gc_perm_end = gc_perm_pool + GC_PERM_POOL_SIZE;
    return gc_try_perm_alloc_pool(sz, align, offset);
}

// **NOT** a safepoint
void *jl_gc_perm_alloc(size_t sz, int zero, unsigned align, unsigned offset)
{
    assert(align < GC_PERM_POOL_LIMIT);
#ifndef MEMDEBUG
    if (__unlikely(sz > GC_PERM_POOL_LIMIT))
#endif
        return gc_perm_alloc_large(sz, zero, align, offset);
    uv_mutex_lock(&gc_perm_lock);
    void *p = gc_perm_alloc_nolock(sz, align, offset);
    uv_mutex_unlock(&gc_perm_lock);
    return p;
}

jl_value_t *jl_gc_permobj(jl_ptls_t _ptls, size_t sz, void *ty, unsigned align) JL_NOTSAFEPOINT
{
    const size_t allocsz = sz + sizeof(jl_taggedvalue_t);
    if (align == 0) {
        align = ((sz == 0) ? sizeof(void*) : (allocsz <= sizeof(void*) * 2 ?
                                                 sizeof(void*) * 2 : 16));
    }
    // like an image object, a mutable one keeps its `objectid` in the word before its header
    jl_datatype_t *dt = (jl_datatype_t*)ty;
    size_t idsz = dt && jl_is_datatype(dt) && dt->name && dt->name->mutabl ? sizeof(void*) : 0;
    char *p = (char*)jl_gc_perm_alloc(allocsz + idsz, 0, align, (idsz + sizeof(void*)) % align);
    jl_value_t *v = jl_valueof(p + idsz);
    if (idsz)
        ((uintptr_t*)v)[-2] = inthash((uintptr_t)v);
    jl_set_typeof(v, (void*)(((uintptr_t)(ty) | GC_PERM_BITS)));
    return v;
}

// The objects of an image have `GC_PERM` in the headers that are part of the image
void jl_gc_notify_image_load(const char* img_data, size_t len)
{
}

void jl_gc_notify_image_alloc(const char* img_data, size_t len)
{
}

// Initialization

static void own_profile_write(void) JL_NOTSAFEPOINT;

void jl_gc_init(void)
{
    jl_gc_init_malloc();
    JL_MUTEX_INIT(&finalizers_lock, "finalizers_lock");
    uv_mutex_init(&own_heap_lock);
    uv_mutex_init(&own_profile_lock);
    uv_mutex_init(&gc_perm_lock);
    arraylist_new(&finalizer_list_marked, 0);
    arraylist_new(&to_finalize, 0);
    jl_init_shared_free_stacks();

    const char *cp = getenv("JULIA_OWN_DEBUG");
    own_debug = cp != NULL && *cp != '\0' && strcmp(cp, "0") != 0;
    cp = getenv("JULIA_OWN_PROFILE");
    if (cp != NULL && *cp != '\0') {
        own_profile_path = strdup(cp);
        cp = getenv("JULIA_OWN_PROFILE_INTERVAL");
        if (cp != NULL && strtoll(cp, NULL, 10) > 0)
            own_profile_interval = strtoll(cp, NULL, 10);
        atexit(own_profile_write);
    }

    // There is no limit to stay under by collecting. This is only what `jl_gc_get_max_memory` says.
    uint64_t hint = jl_options.heap_size_hint;
    if (hint == 0) {
        cp = getenv(HEAP_SIZE_HINT);
        if (cp != NULL)
            hint = parse_heap_size_option(cp, "JULIA_HEAP_SIZE_HINT=\"<size>[<unit>]\"", 1);
    }
    if (hint != 0)
        max_total_memory = hint;
}

void jl_start_gc_threads(void)
{
    // there are none
}

void jl_init_thread_heap(jl_ptls_t ptls)
{
    jl_thread_heap_common_t *common_heap = &ptls->gc_tls_common.heap;
    small_arraylist_new(&common_heap->live_tasks, 0);
    common_heap->live_tasks_trim = 64;
    for (int i = 0; i < JL_N_STACK_POOLS; i++)
        small_arraylist_new(&common_heap->free_stacks[i], 0);
    memset(&ptls->gc_tls_common.gc_num, 0, sizeof(ptls->gc_tls_common.gc_num));
    memset(&ptls->gc_tls, 0, sizeof(ptls->gc_tls));
    jl_gc_pool_t *p = ptls->gc_tls.heap.norm_pools;
    for (int i = 0; i < JL_GC_N_POOLS; i++) {
        p[i].osize = jl_gc_sizeclasses[i];
        // about a page of cells, for each of `freelist` and `spare`
        p[i].batch = OWN_PAGE_SZ / jl_gc_sizeclasses[i];
    }
    arraylist_new(&ptls->finalizers, 0);
    small_arraylist_new(&ptls->lazily_freed_mtarraylist_buffers, 0);
}

// Give the free cells of a thread that will not allocate anymore to the others
void jl_free_thread_gc_state(jl_ptls_t ptls)
{
    for (int i = 0; i < JL_GC_N_POOLS; i++) {
        jl_gc_pool_t *p = &ptls->gc_tls.heap.norm_pools[i];
        if (p->spare != NULL)
            own_batch_push(i, p->spare);
        jl_taggedvalue_t *cells = p->freelist;
        jl_taggedvalue_t *o = p->newpages;
        if (o != NULL) {
            char *end = own_page_data((char*)o - 1) + OWN_PAGE_SZ;
            for (; (char*)o + p->osize <= end; o = (jl_taggedvalue_t*)((char*)o + p->osize)) {
                o->header = own_encode_freed(cells);
                cells = o;
            }
        }
        if (cells != NULL)
            own_batch_push(i, cells);
        p->spare = p->freelist = p->newpages = NULL;
        p->nfree = 0;
    }
}

// Controls. There is no collection, so these only decide when finalizers run.

_Atomic(uint32_t) jl_gc_disable_counter = 1;

JL_DLLEXPORT int jl_gc_enable(int on)
{
    jl_ptls_t ptls = jl_current_task->ptls;
    int prev = !ptls->disable_gc;
    ptls->disable_gc = (on == 0);
    if (on && !prev)
        jl_atomic_fetch_add(&jl_gc_disable_counter, -1);
    else if (prev && !on)
        jl_atomic_fetch_add(&jl_gc_disable_counter, 1);
    return prev;
}

JL_DLLEXPORT void jl_gc_enable_from_nonmutator(int on)
{
    jl_atomic_fetch_add(&jl_gc_disable_counter, on ? -1 : 1);
}

JL_DLLEXPORT int jl_gc_is_globally_enabled(void)
{
    return !jl_atomic_load_acquire(&jl_gc_disable_counter);
}

// Run the finalizers that are pending already, for example those that `finalize` could not run.
// An object that is no longer referenced is not discovered to be so: its finalizer runs at exit.
JL_DLLEXPORT void jl_gc_collect(jl_gc_collection_t collection)
{
    jl_task_t *ct = jl_current_task;
    if (jl_atomic_load_acquire(&jl_gc_disable_counter))
        return;
    int last_errno = errno;
#ifdef _OS_WINDOWS_
    DWORD last_error = GetLastError();
#endif
    if (jl_atomic_load_relaxed(&ct->ptls->gc_state) == JL_GC_STATE_UNSAFE) {
        jl_gc_safepoint_(ct->ptls);
        jl_gc_run_pending_finalizers(ct);
    }
#ifdef _OS_WINDOWS_
    SetLastError(last_error);
#endif
    errno = last_errno;
}

JL_DLLEXPORT int jl_gc_enable_auto_full_collection(int on)
{
    static _Atomic(int) enabled = 1;
    return jl_atomic_exchange(&enabled, on != 0);
}

JL_DLLEXPORT int jl_gc_auto_full_collection_is_enabled(void)
{
    return 0;
}

int gc_is_collector_thread(int tid) JL_NOTSAFEPOINT
{
    return 0;
}

JL_DLLEXPORT const char *jl_gc_active_impl(void)
{
    return "Built with the own heap (compile-time ownership, no garbage collector)";
}

JL_DLLEXPORT void jl_gc_set_max_memory(uint64_t max_mem)
{
    max_total_memory = max_mem;
}

JL_DLLEXPORT uint64_t jl_gc_get_max_memory(void)
{
    return max_total_memory;
}

void jl_gc_notify_task_resume(jl_task_t *task) JL_NOTSAFEPOINT
{
}

// No object is young or old
JL_DLLEXPORT void jl_gc_queue_root(const jl_value_t *ptr) JL_NOTSAFEPOINT
{
}

JL_DLLEXPORT void jl_gc_wb_cold(const void *parent, void *slot, const void *ptr) JL_NOTSAFEPOINT
{
}

JL_DLLEXPORT void jl_gc_multi_wb_cold(const jl_value_t *parent, void *dest, const void *stored,
                                      jl_datatype_t *dt) JL_NOTSAFEPOINT
{
}

// Metrics

static void own_sum_thread_counts(jl_gc_num_t *dest, int64_t *pool_live, int64_t *counted,
                                  int64_t *ndropped, int64_t *dropped) JL_NOTSAFEPOINT
{
    memset(dest, 0, sizeof(*dest));
    *pool_live = *ndropped = *dropped = 0;
    dest->allocd = jl_atomic_load_relaxed(&foreign_gc_num.allocd);
    dest->malloc = jl_atomic_load_relaxed(&foreign_gc_num.malloc);
    dest->realloc = jl_atomic_load_relaxed(&foreign_gc_num.realloc);
    *counted = jl_atomic_load_relaxed(&foreign_counted_allocd);
    int n_threads = jl_atomic_load_acquire(&jl_n_threads);
    jl_ptls_t *all_tls_states = jl_atomic_load_relaxed(&jl_all_tls_states);
    if (all_tls_states == NULL)
        return;
    for (int i = 0; i < n_threads; i++) {
        jl_ptls_t ptls = all_tls_states[i];
        if (ptls == NULL)
            continue;
        jl_thread_gc_num_common_t *num = &ptls->gc_tls_common.gc_num;
        dest->allocd += jl_atomic_load_relaxed(&num->allocd);
        dest->malloc += jl_atomic_load_relaxed(&num->malloc);
        dest->realloc += jl_atomic_load_relaxed(&num->realloc);
        dest->poolalloc += jl_atomic_load_relaxed(&num->poolalloc);
        dest->bigalloc += jl_atomic_load_relaxed(&num->bigalloc);
        *pool_live += jl_atomic_load_relaxed(&num->pool_live_bytes);
        *counted += jl_atomic_load_relaxed(&ptls->gc_tls.counted_allocd);
        *ndropped += jl_atomic_load_relaxed(&ptls->gc_tls.num_dropped);
        *dropped += jl_atomic_load_relaxed(&ptls->gc_tls.bytes_dropped);
    }
}

JL_DLLEXPORT int64_t jl_own_num_dropped(void) JL_NOTSAFEPOINT
{
    jl_gc_num_t num;
    int64_t pool_live, counted, ndropped, dropped;
    own_sum_thread_counts(&num, &pool_live, &counted, &ndropped, &dropped);
    return ndropped;
}

JL_DLLEXPORT int64_t jl_own_bytes_dropped(void) JL_NOTSAFEPOINT
{
    jl_gc_num_t num;
    int64_t pool_live, counted, ndropped, dropped;
    own_sum_thread_counts(&num, &pool_live, &counted, &ndropped, &dropped);
    return dropped;
}

JL_DLLEXPORT int64_t jl_own_live_bytes(void) JL_NOTSAFEPOINT
{
    jl_gc_num_t num;
    int64_t pool_live, counted, ndropped, dropped;
    own_sum_thread_counts(&num, &pool_live, &counted, &ndropped, &dropped);
    return num.allocd - counted - dropped;
}

// There are no collections, so everything allocated is "since the last collection", and all of
// the times and numbers of collections are zero.
JL_DLLEXPORT jl_gc_num_t jl_gc_num(void)
{
    jl_gc_num_t num;
    int64_t pool_live, counted, ndropped, dropped;
    own_sum_thread_counts(&num, &pool_live, &counted, &ndropped, &dropped);
    num.freed = dropped;
    num.freecall = ndropped;
    return num;
}

// By definition, this leaves out what was allocated since the last collection. That is everything,
// so this is the difference between the live bytes and the `allocd` of `jl_gc_num`.
JL_DLLEXPORT int64_t jl_gc_live_bytes(void)
{
    jl_gc_num_t num;
    int64_t pool_live, counted, ndropped, dropped;
    own_sum_thread_counts(&num, &pool_live, &counted, &ndropped, &dropped);
    return -counted - dropped;
}

JL_DLLEXPORT int64_t jl_gc_pool_live_bytes(void)
{
    jl_gc_num_t num;
    int64_t pool_live, counted, ndropped, dropped;
    own_sum_thread_counts(&num, &pool_live, &counted, &ndropped, &dropped);
    return pool_live;
}

JL_DLLEXPORT void jl_gc_get_total_bytes(int64_t *bytes) JL_NOTSAFEPOINT
{
    jl_gc_num_t num;
    int64_t pool_live, counted, ndropped, dropped;
    own_sum_thread_counts(&num, &pool_live, &counted, &ndropped, &dropped);
    // Sync this logic with `base/util.jl:GC_Diff`
    *bytes = num.total_allocd + num.deferred_alloc + num.allocd;
}

static int64_t last_gc_total_bytes = 0;

JL_DLLEXPORT int64_t jl_gc_diff_total_bytes(void) JL_NOTSAFEPOINT
{
    return jl_gc_sync_total_bytes(0);
}

JL_DLLEXPORT int64_t jl_gc_sync_total_bytes(int64_t offset) JL_NOTSAFEPOINT
{
    int64_t oldtb = last_gc_total_bytes;
    int64_t newtb;
    jl_gc_get_total_bytes(&newtb);
    last_gc_total_bytes = newtb - offset;
    return newtb - oldtb;
}

void jl_gc_count_allocd(size_t sz) JL_NOTSAFEPOINT
{
    own_count(jl_current_task->ptls->gc_tls_common.gc_num.allocd, sz);
}

void jl_gc_debug_fprint_status(ios_t *s) JL_NOTSAFEPOINT
{
    jl_gc_num_t num;
    int64_t pool_live, counted, ndropped, dropped;
    own_sum_thread_counts(&num, &pool_live, &counted, &ndropped, &dropped);
    jl_safe_fprintf(s, "Allocations: %" PRIu64 " (Pool: %" PRIu64 "; Big: %" PRIu64 "); Drops: %" PRId64 "\n",
                    num.poolalloc + num.bigalloc, num.poolalloc, num.bigalloc, ndropped);
}

void jl_gc_debug_fprint_critical_error(ios_t *s) JL_NOTSAFEPOINT
{
}

// The interface for foreign types, and for scanning stacks conservatively. Nothing calls the
// functions that mark objects, but packages link to them.

JL_DLLEXPORT int jl_gc_mark_queue_obj(jl_ptls_t ptls, jl_value_t *obj)
{
    return 0;
}

JL_DLLEXPORT void jl_gc_mark_queue_objarray(jl_ptls_t ptls, jl_value_t *parent,
                                            jl_value_t **objs, size_t nobjs)
{
}

JL_DLLEXPORT size_t jl_gc_max_internal_obj_size(void)
{
    return GC_MAX_SZCLASS;
}

// The sweep function of a foreign object never runs, since the object never dies
JL_DLLEXPORT void jl_gc_schedule_foreign_sweepfunc(jl_ptls_t ptls, jl_value_t *obj)
{
}

static _Atomic(int) support_conservative_marking = 0;

JL_DLLEXPORT int jl_gc_enable_conservative_gc_support(void)
{
    return jl_atomic_exchange(&support_conservative_marking, 1);
}

JL_DLLEXPORT int jl_gc_conservative_gc_support_enabled(void) JL_NOTSAFEPOINT
{
    return jl_atomic_load(&support_conservative_marking);
}

// The start of the cell that `p` points into, whether or not there is an object in it
JL_DLLEXPORT jl_taggedvalue_t *jl_gc_find_taggedvalue_pool(char *p, size_t *osize_p) JL_NOTSAFEPOINT
{
    int pool = own_pool_of(p);
    if (pool == OWN_NO_POOL)
        return NULL;
    char *page = own_page_data(p);
    if (p - page < OWN_PAGE_OFFSET)
        return NULL;
    size_t osize = jl_gc_sizeclasses[pool];
    char *cell = p - (p - page - OWN_PAGE_OFFSET) % osize;
    if (cell + osize > page + OWN_PAGE_SZ)
        return NULL;
    if (osize_p != NULL)
        *osize_p = osize;
    return (jl_taggedvalue_t*)cell;
}

// Whether a cell holds an object (that is not just a buffer). A page starts out zeroed.
static int own_cell_is_object(jl_taggedvalue_t *o) JL_NOTSAFEPOINT
{
    uintptr_t header = jl_atomic_load_relaxed((_Atomic(uintptr_t)*)&o->header);
    uintptr_t tag = header & ~(uintptr_t)15;
    return tag != 0 && !own_header_is_freed(header) && tag != jl_buff_tag;
}

JL_DLLEXPORT jl_value_t *jl_gc_internal_obj_base_ptr(void *p)
{
    jl_taggedvalue_t *o = jl_gc_find_taggedvalue_pool((char*)p - 1, NULL);
    return o != NULL && own_cell_is_object(o) ? jl_valueof(o) : NULL;
}

// Leak profile: what was allocated but not dropped. Rather than counting allocations, this looks at
// the objects that are in the heap when the process exits.

typedef struct {
    jl_value_t *type; // NULL for a buffer
    int pool; // OWN_NO_POOL for a big object
    size_t count;
    size_t bytes;
    size_t data_bytes; // of the malloc'd data of `Memory` objects
} own_type_stat_t;

typedef struct {
    own_type_stat_t *items; // open addressing, unused where `count` is 0
    size_t max; // power of 2
    size_t len;
} own_type_stats_t;

static own_type_stat_t *own_stat_get(own_type_stats_t *t, jl_value_t *type, int pool) JL_NOTSAFEPOINT
{
    if (2 * t->len >= t->max) {
        own_type_stats_t old = *t;
        t->max = old.max == 0 ? 1024 : 2 * old.max;
        t->items = (own_type_stat_t*)calloc_s(t->max * sizeof(own_type_stat_t));
        t->len = 0;
        for (size_t i = 0; i < old.max; i++) {
            if (old.items[i].count != 0)
                *own_stat_get(t, old.items[i].type, old.items[i].pool) = old.items[i];
        }
        free(old.items);
    }
    size_t i = inthash((uintptr_t)type + pool) & (t->max - 1);
    while (t->items[i].count != 0 && (t->items[i].type != type || t->items[i].pool != pool))
        i = (i + 1) & (t->max - 1);
    if (t->items[i].count == 0) {
        // the caller must increment `count`
        t->items[i].type = type;
        t->items[i].pool = pool;
        t->len++;
    }
    return &t->items[i];
}

static void own_stat_add(own_type_stats_t *t, jl_taggedvalue_t *o, int pool, size_t sz) JL_NOTSAFEPOINT
{
    jl_value_t *v = jl_valueof(o);
    uintptr_t header = own_header_load(v);
    uintptr_t tag = header & ~(uintptr_t)15;
    if (tag == 0 || own_header_is_freed(header))
        return;
    size_t data = 0;
    jl_value_t *type = NULL;
    if (tag != jl_buff_tag) {
        type = jl_typeof(v);
        if (jl_is_genericmemory(v) && jl_genericmemory_how((jl_genericmemory_t*)v) == JL_GENERICMEMORY_GCMANAGED)
            data = memory_block_usable_size(own_memory_data_base((jl_genericmemory_t*)v, header),
                                            !(header & OWN_DATA_LIBC));
    }
    own_type_stat_t *s = own_stat_get(t, type, pool);
    s->count++;
    s->bytes += sz;
    s->data_bytes += data;
}

static int own_stat_cmp(const void *_a, const void *_b) JL_NOTSAFEPOINT
{
    const own_type_stat_t *a = (const own_type_stat_t*)_a, *b = (const own_type_stat_t*)_b;
    size_t x = a->bytes + a->data_bytes, y = b->bytes + b->data_bytes;
    return x < y ? 1 : x > y ? -1 : 0;
}

static void own_print_type(ios_t *f, jl_value_t *type) JL_NOTSAFEPOINT
{
    if (type == NULL) {
        ios_puts("(buffer)", f);
        return;
    }
    ios_t s;
    ios_mem(&s, 0);
    jl_static_show((JL_STREAM*)&s, type);
    ios_write(f, s.buf, s.size > 300 ? 300 : s.size);
    if (s.size > 300)
        ios_puts("...", f);
    ios_close(&s);
}

static void own_print_stats(ios_t *f, own_type_stats_t *t, int by_class, size_t limit) JL_NOTSAFEPOINT
{
    size_t n = 0;
    for (size_t i = 0; i < t->max; i++) {
        if (t->items[i].count != 0)
            t->items[n++] = t->items[i];
    }
    if (n == 0)
        return;
    qsort(t->items, n, sizeof(own_type_stat_t), own_stat_cmp);
    for (size_t i = 0; i < n && i < limit; i++) {
        own_type_stat_t *s = &t->items[i];
        ios_printf(f, "%14zu %14zu %12zu", s->bytes + s->data_bytes, s->data_bytes, s->count);
        if (by_class && s->pool == OWN_NO_POOL)
            ios_printf(f, "%7s", "big");
        else if (by_class)
            ios_printf(f, "%7d", jl_gc_sizeclasses[s->pool]);
        ios_puts("  ", f);
        if (by_class != 2)
            own_print_type(f, s->type);
        ios_putc('\n', f);
    }
    if (n > limit)
        ios_printf(f, "... and %zu more\n", n - limit);
}

// A table from strings to a number of bytes
typedef struct {
    char *key;
    size_t bytes;
    size_t last_sample; // to count every sample only once
} own_name_stat_t;

typedef struct {
    own_name_stat_t *items;
    size_t max;
    size_t len;
} own_name_stats_t;

static void own_name_add(own_name_stats_t *t, const char *key, size_t bytes, size_t sample) JL_NOTSAFEPOINT
{
    if (2 * t->len >= t->max) {
        own_name_stats_t old = *t;
        t->max = old.max == 0 ? 1024 : 2 * old.max;
        t->items = (own_name_stat_t*)calloc_s(t->max * sizeof(own_name_stat_t));
        for (size_t i = 0; i < old.max; i++) {
            if (old.items[i].key == NULL)
                continue;
            size_t j = memhash(old.items[i].key, strlen(old.items[i].key)) & (t->max - 1);
            while (t->items[j].key != NULL)
                j = (j + 1) & (t->max - 1);
            t->items[j] = old.items[i];
        }
        free(old.items);
    }
    size_t i = memhash(key, strlen(key)) & (t->max - 1);
    while (t->items[i].key != NULL && strcmp(t->items[i].key, key) != 0)
        i = (i + 1) & (t->max - 1);
    if (t->items[i].key == NULL) {
        t->items[i].key = strdup(key);
        t->len++;
    }
    else if (t->items[i].last_sample == sample) {
        return;
    }
    t->items[i].bytes += bytes;
    t->items[i].last_sample = sample;
}

static int own_name_cmp(const void *_a, const void *_b) JL_NOTSAFEPOINT
{
    const own_name_stat_t *a = (const own_name_stat_t*)_a, *b = (const own_name_stat_t*)_b;
    return a->bytes < b->bytes ? 1 : a->bytes > b->bytes ? -1 : 0;
}

static void own_print_names(ios_t *f, own_name_stats_t *t, size_t limit) JL_NOTSAFEPOINT
{
    size_t n = 0;
    for (size_t i = 0; i < t->max; i++) {
        if (t->items[i].key != NULL)
            t->items[n++] = t->items[i];
    }
    if (n == 0)
        return;
    qsort(t->items, n, sizeof(own_name_stat_t), own_name_cmp);
    for (size_t i = 0; i < n && i < limit; i++)
        ios_printf(f, "%14zu  %s\n", t->items[i].bytes, t->items[i].key);
    if (n > limit)
        ios_printf(f, "... and %zu more\n", n - limit);
}

// The names of the frames of a backtrace entry, innermost first. Those of Julia code start with a
// letter that says whether they were compiled ('J') or interpreted ('I'), those of C with a 'C'.
#define OWN_MAX_INLINED 12
typedef struct {
    int n;
    char *names[OWN_MAX_INLINED];
} own_frame_names_t;

static char *own_format_frame(char kind, const char *func, const char *file, int line) JL_NOTSAFEPOINT
{
    char buf[512];
    // the last two components of the path are enough
    const char *p = file + strlen(file);
    for (int slashes = 0; p > file; p--) {
        if (p[-1] == '/' && ++slashes == 2)
            break;
    }
    if (*p == '\0')
        snprintf(buf, sizeof(buf), "%c%s", kind, func);
    else
        snprintf(buf, sizeof(buf), "%c%s (%s:%d)", kind, func, p, line);
    return strdup(buf);
}

static own_frame_names_t *own_frame_names(htable_t *cache, jl_bt_element_t *entry) JL_NOTSAFEPOINT
{
    void *key;
    if (jl_bt_is_native(entry))
        key = (void*)entry[0].uintptr;
    else if (jl_bt_entry_tag(entry) == JL_BT_INTERP_FRAME_TAG)
        key = (void*)jl_bt_entry_jlvalue(entry, 0);
    else
        return NULL;
    void **bp = ptrhash_bp(cache, key);
    if (*bp != HT_NOTFOUND)
        return (own_frame_names_t*)*bp;
    own_frame_names_t *names = (own_frame_names_t*)calloc_s(sizeof(own_frame_names_t));
    *bp = names;
    if (jl_bt_is_native(entry)) {
        jl_frame_t *frames = NULL;
        // the instruction before the return address
        int n = jl_getFunctionInfo(&frames, (uintptr_t)key - 1, 0, 0);
        for (int i = 0; i < n; i++) {
            jl_code_instance_t *ci = frames[i].ci;
            if (ci != NULL && names->n < OWN_MAX_INLINED && jl_is_method(jl_get_ci_mi(ci)->def.method) &&
                (frames[i].func_name == NULL || frames[i].fromC)) {
                // compiled without debug info
                jl_method_t *m = jl_get_ci_mi(ci)->def.method;
                names->names[names->n++] = own_format_frame('J', jl_symbol_name(m->name), jl_symbol_name(m->file), m->line);
            }
            else if (frames[i].func_name != NULL && names->n < OWN_MAX_INLINED)
                names->names[names->n++] = own_format_frame(frames[i].fromC ? 'C' : 'J', frames[i].func_name,
                    frames[i].file_name ? frames[i].file_name : "", frames[i].line);
            free(frames[i].func_name);
            free(frames[i].file_name);
        }
        free(frames);
    }
    else {
        jl_value_t *code = (jl_value_t*)key;
        if (jl_is_code_instance(code))
            code = (jl_value_t*)jl_get_ci_mi((jl_code_instance_t*)code);
        if (jl_is_method_instance(code) && jl_is_method(((jl_method_instance_t*)code)->def.method)) {
            jl_method_t *m = ((jl_method_instance_t*)code)->def.method;
            names->names[names->n++] = own_format_frame('I', jl_symbol_name(m->name), jl_symbol_name(m->file), m->line);
        }
        else {
            names->names[names->n++] = strdup("Itoplevel");
        }
    }
    return names;
}

static int own_is_allocator_frame(const char *name) JL_NOTSAFEPOINT
{
    return strncmp(name, "Cown_", 5) == 0 || strncmp(name, "Crec_backtrace", 14) == 0 ||
        strncmp(name, "Cjl_gc_", 7) == 0 || strncmp(name, "Cijl_gc_", 8) == 0 ||
        strncmp(name, "Cjl_unw", 7) == 0;
}

static void own_print_samples(ios_t *f) JL_NOTSAFEPOINT
{
    htable_t cache, bigs;
    htable_new(&cache, 0);
    htable_new(&bigs, 0);
    for (bigval_t *b = own_bigvals; b != NULL; b = b->next)
        ptrhash_put(&bigs, jl_valueof(&b->header), b);
    own_name_stats_t self = {0}, inclusive = {0}, stacks = {0};
    size_t total = 0, live = 0;
    for (size_t i = 0; i < own_num_samples; i++) {
        own_sample_t *s = &own_samples[i];
        total += s->bytes;
        // The cell may have been reused for another object. It counts for that one too, then.
        if (own_pool_of(jl_astaggedvalue(s->v)) != OWN_NO_POOL ? own_header_is_freed(own_header_load(s->v)) :
            !ptrhash_has(&bigs, s->v))
            continue;
        live += s->bytes;
        char stack[4096];
        size_t len = 0;
        int njulia = 0, seenc = 0;
        const char *last = NULL;
        jl_bt_element_t *bt = own_sample_bt + s->bt_start;
        for (size_t j = 0; j < s->bt_size; j += jl_bt_entry_size(bt + j)) {
            own_frame_names_t *names = own_frame_names(&cache, bt + j);
            for (int k = 0; names != NULL && k < names->n; k++) {
                const char *name = names->names[k];
                // a function often has another entry point, with the generic calling convention
                if (last != NULL && strcmp(last, name) == 0)
                    continue;
                last = name;
                if (name[0] == 'C') {
                    // the innermost function of the runtime that is not the allocator
                    if (njulia != 0 || seenc || own_is_allocator_frame(name))
                        continue;
                    seenc = 1;
                }
                else {
                    if (njulia++ == 0)
                        own_name_add(&self, name + 1, s->bytes, i + 1);
                    own_name_add(&inclusive, name + 1, s->bytes, i + 1);
                }
                if (njulia <= 6 && len < sizeof(stack))
                    len += snprintf(stack + len, sizeof(stack) - len, "%s%s%s", len ? " < " : "",
                                    name[0] == 'C' ? "[C] " : name[0] == 'I' ? "[interp] " : "", name + 1);
            }
        }
        if (njulia == 0)
            own_name_add(&self, "(no julia frame)", s->bytes, i + 1);
        own_name_add(&stacks, len ? stack : "(unknown)", s->bytes, i + 1);
    }
    ios_printf(f, "\n== samples: one per %" PRId64 " bytes allocated, for %zu bytes, of which %zu are live\n",
               own_profile_interval, total, live);
    ios_printf(f, "\n== live bytes (estimate) by innermost julia function, including the runtime that it calls\n");
    own_print_names(f, &self, 400);
    ios_printf(f, "\n== live bytes (estimate) by any julia function on the stack\n");
    own_print_names(f, &inclusive, 400);
    ios_printf(f, "\n== live bytes (estimate) by the innermost frames of the stack\n");
    own_print_names(f, &stacks, 400);
}

// JULIA_OWN_PROFILE may contain %p, for the process id
static void own_profile_filename(char *buf, size_t n) JL_NOTSAFEPOINT
{
    const char *p = strstr(own_profile_path, "%p");
    if (p == NULL)
        snprintf(buf, n, "%s", own_profile_path);
    else
        snprintf(buf, n, "%.*s%d%s", (int)(p - own_profile_path), own_profile_path, (int)uv_os_getpid(), p + 2);
}

static void own_profile_write(void)
{
    if (jl_get_current_task() == NULL)
        return; // the runtime was not initialized, or not from this thread
    char path[4096];
    own_profile_filename(path, sizeof(path));
    ios_t f;
    if (ios_file(&f, path, 0, 1, 1, 1) == NULL) {
        jl_safe_printf("WARNING: cannot write the ownership profile to %s\n", path);
        return;
    }
    uv_mutex_lock(&own_profile_lock);
    own_type_stats_t types = {0}, classes = {0}, types_classes = {0};
    // Other threads might still run, which can make this somewhat inaccurate.
    // The cells that no thread has used yet are zero.
    uv_mutex_lock(&own_heap_lock);
    size_t nchunks = own_num_chunks, npages = 0;
    for (size_t c = 0; c < nchunks; c++) {
        for (size_t p = 1; p < OWN_PAGES_PER_CHUNK; p++) {
            int pool = jl_atomic_load_relaxed(&own_chunks[c]->pool[p]);
            if (pool == OWN_NO_POOL)
                continue;
            npages++;
            size_t osize = jl_gc_sizeclasses[pool];
            char *page = (char*)own_chunks[c] + p * OWN_PAGE_SZ;
            for (size_t o = OWN_PAGE_OFFSET; o + osize <= OWN_PAGE_SZ; o += osize)
                own_stat_add(&types_classes, (jl_taggedvalue_t*)(page + o), pool, osize);
        }
    }
    uv_mutex_unlock(&own_heap_lock);
    for (bigval_t *b = own_bigvals; b != NULL; b = b->next)
        own_stat_add(&types_classes, (jl_taggedvalue_t*)&b->header, OWN_NO_POOL, b->sz);
    size_t count = 0, bytes = 0;
    for (size_t i = 0; i < types_classes.max; i++) {
        own_type_stat_t s = types_classes.items[i];
        if (s.count == 0)
            continue;
        count += s.count;
        bytes += s.bytes + s.data_bytes;
        own_type_stat_t *t = own_stat_get(&types, s.type, 0);
        t->count += s.count;
        t->bytes += s.bytes;
        t->data_bytes += s.data_bytes;
        t = own_stat_get(&classes, NULL, s.pool);
        t->count += s.count;
        t->bytes += s.bytes;
        t->data_bytes += s.data_bytes;
    }
    jl_gc_num_t num;
    int64_t pool_live, counted, ndropped, dropped;
    own_sum_thread_counts(&num, &pool_live, &counted, &ndropped, &dropped);
    ios_printf(&f, "== ownership heap at exit\n");
    ios_printf(&f, "allocated bytes     %14" PRId64 "\n", num.allocd - counted);
    ios_printf(&f, "allocated objects   %14" PRIu64 "\n", num.poolalloc + num.bigalloc);
    ios_printf(&f, "dropped bytes       %14" PRId64 "\n", dropped);
    ios_printf(&f, "dropped objects     %14" PRId64 "\n", ndropped);
    ios_printf(&f, "live bytes          %14" PRId64 "\n", num.allocd - counted - dropped);
    ios_printf(&f, "live bytes found    %14zu\n", bytes);
    ios_printf(&f, "live objects found  %14zu\n", count);
    ios_printf(&f, "pool pages          %14zu bytes\n", npages * OWN_PAGE_SZ);
    ios_printf(&f, "counted malloc      %14" PRId64 " bytes allocated (not part of the heap)\n", counted);
#ifndef _OS_WINDOWS_
    struct rusage ru;
    if (getrusage(RUSAGE_SELF, &ru) == 0)
        ios_printf(&f, "peak RSS            %14ld kB\n", (long)ru.ru_maxrss);
#endif
    ios_printf(&f, "\n== by type\n%14s %14s %12s  type\n", "bytes", "of it malloc", "objects");
    own_print_stats(&f, &types, 0, 300);
    ios_printf(&f, "\n== by size class (including the tag)\n%14s %14s %12s  class\n", "bytes", "of it malloc", "objects");
    own_print_stats(&f, &classes, 2, 100);
    ios_printf(&f, "\n== by type and size class\n%14s %14s %12s  class type\n", "bytes", "of it malloc", "objects");
    own_print_stats(&f, &types_classes, 1, 400);
    own_print_samples(&f);
    uv_mutex_unlock(&own_profile_lock);
    ios_close(&f);
}

// Things that only a collector can provide

JL_DLLEXPORT double jl_gc_page_utilization_stats[JL_GC_N_MAX_POOLS]; // read by base/timing.jl

JL_DLLEXPORT uint64_t jl_get_pg_size(void)
{
    return OWN_PAGE_SZ;
}

JL_DLLEXPORT void jl_gc_take_page_profile(ios_t *stream)
{
    jl_error("page profiles are not supported: there is no garbage collector");
}

JL_DLLEXPORT void jl_gc_take_heap_snapshot(ios_t *nodes, ios_t *edges, ios_t *strings, ios_t *json,
                                           char all_one, char redact_data)
{
    jl_error("heap snapshots are not supported: there is no garbage collector. "
             "Set JULIA_OWN_PROFILE=<file> to get a profile of the live objects at exit.");
}
