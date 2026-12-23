; This file is a part of Julia. License is MIT: https://julialang.org/license

; RUN: opt --load-pass-plugin=libjulia-codegen%{shlibext} -passes='function(LateLowerGCFrame,FinalLowerGC,gvn)' -S %s | FileCheck %s

; With a tracing collector, this tests that the loads of the GC tags in a write barrier are volatile, so that
; GVN cannot constant-fold them (issue #59547). The ownership heap has no such loads: every kind of barrier
; must disappear, without leaving a load of a tag behind and without affecting the stores that it follows.

@tag = external addrspace(10) global {}, align 16

declare void @julia.object_write_barrier({} addrspace(10)*, ...)
declare {}*** @julia.get_pgcstack()
declare {} addrspace(10)* @julia.gc_alloc_obj({}**, i64, {} addrspace(10)*)

; The allocations and their tags are unaffected
; CHECK-LABEL: @test_writebarrier_volatile_tags
define {} addrspace(10)* @test_writebarrier_volatile_tags() {
top:
  %pgcstack = call {}*** @julia.get_pgcstack()
  %current_task = bitcast {}*** %pgcstack to {}**
  %parent = call {} addrspace(10)* @julia.gc_alloc_obj({}** %current_task, i64 8, {} addrspace(10)* @tag)
  %child = call {} addrspace(10)* @julia.gc_alloc_obj({}** %current_task, i64 8, {} addrspace(10)* @tag)
  call void ({} addrspace(10)*, ...) @julia.object_write_barrier({} addrspace(10)* %parent, {} addrspace(10)* %child)
  ret {} addrspace(10)* %parent

; CHECK: %parent = call {{.*}} @ijl_gc_small_alloc({{.*}} @tag
; CHECK: %child = call {{.*}} @ijl_gc_small_alloc({{.*}} @tag
; CHECK-NOT: load atomic
; CHECK-NOT: br i1
; CHECK-NOT: gc_queue_root
; CHECK-NOT: write_barrier
; CHECK: ret ptr addrspace(10) %parent
}

; The same for barriers on a field, which also name the slot. (The last one stores only null.)
declare void @julia.field_write_barrier.p11(ptr addrspace(10), ptr addrspace(11), ptr addrspace(10), ...)
declare void @julia.field_write_barrier.p13(ptr addrspace(10), ptr addrspace(13), ptr addrspace(10), ...)

; CHECK-LABEL: @field_barrier_children(
; CHECK-NOT: getelementptr
; CHECK-NOT: load
; CHECK-NOT: gc_queue_root
; CHECK-NOT: write_barrier
; CHECK: ret void
define void @field_barrier_children(ptr addrspace(10) %parent, ptr addrspace(11) %slot, ptr addrspace(10) %child) {
  %pgcstack = call ptr @julia.get_pgcstack()
  call void (ptr addrspace(10), ptr addrspace(11), ptr addrspace(10), ...) @julia.field_write_barrier.p11(ptr addrspace(10) %parent, ptr addrspace(11) %slot, ptr addrspace(10) null, ptr addrspace(11) %slot, ptr addrspace(10) %child)
  ret void
}

; CHECK-LABEL: @field_barrier_clear_loaded(
; CHECK-NOT: load
; CHECK-NOT: write_barrier
; CHECK: ret void
define void @field_barrier_clear_loaded(ptr addrspace(10) %parent, ptr addrspace(13) %slot) {
  %pgcstack = call ptr @julia.get_pgcstack()
  call void (ptr addrspace(10), ptr addrspace(13), ptr addrspace(10), ...) @julia.field_write_barrier.p13(ptr addrspace(10) %parent, ptr addrspace(13) %slot, ptr addrspace(10) null)
  ret void
}
