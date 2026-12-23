// This file is a part of Julia. License is MIT: https://julialang.org/license

// Meant to be included in "julia_threads.h"
#ifndef JL_GC_TLS_COMMON_H
#define JL_GC_TLS_COMMON_H

#include "julia_atomics.h"

// GC threading ------------------------------------------------------------------

#include "arraylist.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
    // live tasks started on this thread
    // that are holding onto a stack from the pool
    small_arraylist_t live_tasks;
    // length of `live_tasks` at which to look for tasks that have finished
    size_t live_tasks_trim;

    // number of large buffers allocated, used to stagger their start
    size_t large_malloc_count;

#define JL_N_STACK_POOLS 16
    small_arraylist_t free_stacks[JL_N_STACK_POOLS];
} jl_thread_heap_common_t;

typedef struct {
    _Atomic(int64_t) allocd;
    _Atomic(int64_t) pool_live_bytes;
    _Atomic(uint64_t) malloc;
    _Atomic(uint64_t) realloc;
    _Atomic(uint64_t) poolalloc;
    _Atomic(uint64_t) bigalloc;
} jl_thread_gc_num_common_t;

typedef struct {
    jl_thread_heap_common_t heap;
    jl_thread_gc_num_common_t gc_num;
} jl_gc_tls_states_common_t;

#ifdef __cplusplus
}
#endif

#endif // JL_GC_TLS_COMMON_H
