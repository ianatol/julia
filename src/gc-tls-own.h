// This file is a part of Julia. License is MIT: https://julialang.org/license

// Meant to be included in "julia_threads.h"
#ifndef JL_GC_TLS_H
#define JL_GC_TLS_H

#include "julia_atomics.h"
#include "arraylist.h"

#ifdef __cplusplus
extern "C" {
#endif

// One size class of a thread's ownership heap (see gc-own.c).
typedef struct {
    struct _jl_taggedvalue_t *freelist; // cells dropped by this thread, reused last-in first-out
    struct _jl_taggedvalue_t *spare; // one full batch of dropped cells, see `own_pool_push`
    struct _jl_taggedvalue_t *newpages; // next never-used cell of the current page
    uint32_t nfree; // upper bound on the number of cells in `freelist`
    uint32_t batch; // number of cells after which `freelist` becomes a batch
    uint16_t osize; // size of the cells
} jl_gc_pool_t;

typedef struct {
#define JL_GC_N_MAX_POOLS 51 // conservative. must be kept in sync with `src/julia_internal.h`
    jl_gc_pool_t norm_pools[JL_GC_N_MAX_POOLS];
} jl_thread_heap_t;

typedef struct {
    jl_thread_heap_t heap;
    // Only the owning thread writes these, other threads sum them up. They never reset.
    _Atomic(int64_t) num_dropped; // heap objects released by `jl_own_drop`
    _Atomic(int64_t) bytes_dropped; // bytes of those, including the buffers they owned
    // Bytes of `gc_num.allocd` from the counted malloc family, which no drop ever returns.
    // Unlike the others, this may be written in a gc-safe region.
    _Atomic(int64_t) counted_allocd;
    // bytes until the leak profile takes its next sample, see `own_profile_sample`
    int64_t sample_countdown;
} jl_gc_tls_states_t;

#ifdef __cplusplus
}
#endif

#endif // JL_GC_TLS_H
