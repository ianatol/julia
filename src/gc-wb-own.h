// This file is a part of Julia. License is MIT: https://julialang.org/license

// ========================================================================= //
// Runtime Write-Barriers
// ========================================================================= //

// The ownership heap never traces the object graph, so a store of a reference needs no
// bookkeeping. The barriers remain as the interface that the runtime is written against; all of
// them are no-ops, except that the copy and clear operations still copy and clear.

#ifndef JL_GC_WB_H
#define JL_GC_WB_H

#ifdef __cplusplus
extern "C" {
#endif

STATIC_INLINE void jl_gc_wb(const void *parent JL_UNUSED, void *slot JL_UNUSED, const void *ptr JL_UNUSED) JL_NOTSAFEPOINT {}
STATIC_INLINE void jl_gc_wb_object(const void *parent JL_UNUSED) JL_NOTSAFEPOINT {}
STATIC_INLINE void jl_gc_wb_finalizer_queue(arraylist_t *queue JL_UNUSED) JL_NOTSAFEPOINT {}
STATIC_INLINE void jl_gc_wb_fresh(const void *parent JL_UNUSED, void *slot JL_UNUSED, const void *ptr JL_UNUSED) JL_NOTSAFEPOINT {}
STATIC_INLINE void jl_gc_wb_current_task(const void *parent JL_UNUSED, void *slot JL_UNUSED, const void *ptr JL_UNUSED) JL_NOTSAFEPOINT {}
STATIC_INLINE void jl_gc_wb_knownold(const void *parent JL_UNUSED, void *slot JL_UNUSED, const void *ptr JL_UNUSED) JL_NOTSAFEPOINT {}
STATIC_INLINE void jl_gc_multi_wb(const void *parent JL_UNUSED, void *dest JL_UNUSED, const jl_value_t *ptr JL_UNUSED) JL_NOTSAFEPOINT {}
STATIC_INLINE void jl_gc_wb_module_usings(const void *mod JL_UNUSED, const void *from JL_UNUSED) JL_NOTSAFEPOINT {}

STATIC_INLINE void jl_gc_genericmemory_copy_boxed(const jl_value_t *dest_owner JL_UNUSED, _Atomic(void*) *dest_p,
                                                  jl_genericmemory_t *src JL_UNUSED, _Atomic(void*) *src_p,
                                                  size_t n) JL_NOTSAFEPOINT
{
    memmove_refs(dest_p, src_p, n);
}

STATIC_INLINE void jl_gc_genericmemory_copy_ptr(const jl_value_t *owner JL_UNUSED, char *destdata,
                                          jl_genericmemory_t *src JL_UNUSED, char *srcdata,
                                          size_t n, jl_datatype_t *dt) JL_NOTSAFEPOINT
{
    size_t stride = dt->layout->size / sizeof(void*);
    memmove_refs((_Atomic(void*)*)destdata, (_Atomic(void*)*)srcdata, n * stride);
}

STATIC_INLINE void jl_gc_genericmemory_clear(const jl_value_t *owner JL_UNUSED,
                                          jl_genericmemory_t *m JL_UNUSED, char *data,
                                          size_t nbytes) JL_NOTSAFEPOINT
{
    memset(data, 0, nbytes);
}

#ifdef __cplusplus
}
#endif

#endif
