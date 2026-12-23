// This file is a part of Julia. License is MIT: https://julialang.org/license

/*
 * The ownership heap: Julia's only heap.
 *
 * There is no collector. Nothing is ever marked, swept or stopped. A heap object is released
 * exactly when compiled code executes a `drop` that the borrow checker inserted (see
 * doc/src/devdocs/borrowck.md); an object that is never dropped lives until the process exits.
 *
 * - Small objects come from size-class pools. A pool page only ever holds cells of one class,
 *   so a dropped cell can be handed out again for any object of its class. The pages of all
 *   threads live in large aligned chunks, which is how a drop finds the class of an object.
 * - Big objects and the data of large `Memory` objects are `malloc`ed individually.
 * - Permanent objects (image objects and those from `jl_gc_permobj`) have `GC_PERM` set in
 *   their header and are never released.
 */

#ifndef JL_GC_OWN_H
#define JL_GC_OWN_H

#include "gc-common.h"
#include "julia.h"
#include "julia_internal.h"

#ifdef __cplusplus
extern "C" {
#endif

// The low 3 bits of an object's header. Only the tag bits above `GC_PERM` say what type it has,
// so that these are free to be changed at any time after the allocation.
typedef enum {
    // the object must not be dropped, since something besides its owner knows its address: it
    // has a finalizer, or it is the target of a `WeakRef`
    OWN_PINNED = 1,
    // `Memory` with malloc'd data only: how to free the data
    OWN_DATA_LIBC = 2, // allocated by `malloc` rather than `jl_malloc_aligned`
    OWN_DATA_OFFSET = 4, // starts past its allocation, within the first page of it
    // not an object, but a dropped cell; the other bits of the header are the next free cell
    OWN_FREED = 6, // the two kinds of data above are mutually exclusive
    // permanent, see `GC_PERM_BITS`
    OWN_STATE_PERM = 7,
    OWN_STATE_MASK = 7,
} own_header_state_t;

#define OWN_PAGE_LG2 14 // log2(size of a page); `jl_gc_sizeclasses` is computed for this
#define OWN_PAGE_SZ ((size_t)1 << OWN_PAGE_LG2)
// offset of the first cell in a page, such that objects (which follow a tag) are aligned
#define OWN_PAGE_OFFSET (JL_HEAP_ALIGNMENT - (sizeof(jl_taggedvalue_t) % JL_HEAP_ALIGNMENT))
#ifdef _P64
#define OWN_CHUNK_LG2 26 // log2(size of a chunk), 64 MB
#define OWN_ADDRESS_BITS 48 // of user space
#else
#define OWN_CHUNK_LG2 22 // 4 MB
#define OWN_ADDRESS_BITS 32
#endif
#define OWN_CHUNK_SZ ((size_t)1 << OWN_CHUNK_LG2)
#define OWN_PAGES_PER_CHUNK ((size_t)1 << (OWN_CHUNK_LG2 - OWN_PAGE_LG2))
#define OWN_NO_POOL 0xff

// The first page of a chunk is its header
typedef struct {
    // size class of each page, or `OWN_NO_POOL`
    _Atomic(uint8_t) pool[OWN_PAGES_PER_CHUNK];
} own_chunk_t;
static_assert(sizeof(own_chunk_t) <= OWN_PAGE_SZ, "chunk header must fit in a page");
static_assert(JL_GC_N_POOLS < OWN_NO_POOL, "");

STATIC_INLINE uintptr_t own_header_load(jl_value_t *v) JL_NOTSAFEPOINT
{
    return jl_atomic_load_relaxed((_Atomic(uintptr_t)*)&jl_astaggedvalue(v)->header);
}

STATIC_INLINE int own_header_is_freed(uintptr_t header) JL_NOTSAFEPOINT
{
    return (header & OWN_STATE_MASK) == OWN_FREED;
}

// Never drop `v`, see `OWN_PINNED`
void own_pin(jl_value_t *v) JL_NOTSAFEPOINT;

#ifdef __cplusplus
}
#endif

#endif // JL_GC_OWN_H
