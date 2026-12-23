; This file is a part of Julia. License is MIT: https://julialang.org/license

; RUN: opt --load-pass-plugin=libjulia-codegen%{shlibext} -passes='function(OwnDropCheck)' -S %s | FileCheck %s

@tag = external addrspace(10) global i8

declare ptr @julia.get_pgcstack()
declare noalias ptr addrspace(10) @julia.gc_alloc_obj(ptr, i64, ptr addrspace(10))
declare void @julia.own_drop(ptr addrspace(10))
declare void @julia.own_drop_deep(ptr addrspace(10))
declare ptr addrspace(13) @julia.gc_loaded(ptr addrspace(10), ptr)
declare ptr @julia.pointer_from_objref(ptr addrspace(11))
declare token @llvm.julia.gc_preserve_begin(...)
declare void @llvm.julia.gc_preserve_end(token)
declare void @ext()
declare void @take(ptr addrspace(10))
declare ptr addrspace(10) @make()

; CHECK-LABEL: @use_before
; CHECK: %x = load i64, ptr addrspace(11) %d, align 8{{$}}
; CHECK: call void @julia.own_drop(
define i64 @use_before(ptr addrspace(10) %v) {
  %d = addrspacecast ptr addrspace(10) %v to ptr addrspace(11)
  %x = load i64, ptr addrspace(11) %d, align 8, !invariant.load !0
  call void @julia.own_drop(ptr addrspace(10) %v)
  ret i64 %x
}

; CHECK-LABEL: @use_after
; CHECK-NOT: call void @julia.own_drop(
; CHECK: invariant.load
define i64 @use_after(ptr addrspace(10) %v) {
  %d = addrspacecast ptr addrspace(10) %v to ptr addrspace(11)
  call void @julia.own_drop(ptr addrspace(10) %v)
  %x = load i64, ptr addrspace(11) %d, align 8, !invariant.load !0
  ret i64 %x
}

; the metadata of a constant location is stripped where a drop remains
; CHECK-LABEL: @strip_tbaa
; CHECK: load i64, ptr addrspace(11) %d, align 8, !tbaa ![[MUT:[0-9]+]]
; CHECK: call void @julia.own_drop(
define i64 @strip_tbaa(ptr addrspace(10) %v) {
  %d = addrspacecast ptr addrspace(10) %v to ptr addrspace(11)
  %x = load i64, ptr addrspace(11) %d, align 8, !tbaa !1
  call void @julia.own_drop(ptr addrspace(10) %v)
  ret i64 %x
}

; the data pointer of a Memory
; CHECK-LABEL: @data_after
; CHECK-NOT: call void @julia.own_drop(
define i64 @data_after(ptr addrspace(10) %v, i64 %i) {
  %d = addrspacecast ptr addrspace(10) %v to ptr addrspace(11)
  %pp = getelementptr inbounds i8, ptr addrspace(11) %d, i64 8
  %p = load ptr, ptr addrspace(11) %pp, align 8
  %data = call ptr addrspace(13) @julia.gc_loaded(ptr addrspace(10) %v, ptr %p)
  %e = getelementptr inbounds i64, ptr addrspace(13) %data, i64 %i
  call void @julia.own_drop(ptr addrspace(10) %v)
  %x = load i64, ptr addrspace(13) %e, align 8
  ret i64 %x
}

; another object that this one refers to outlives a shallow drop, but not a deep one
; CHECK-LABEL: @field_shallow
; CHECK: call void @julia.own_drop(
define ptr addrspace(10) @field_shallow(ptr addrspace(10) %v) {
  %d = addrspacecast ptr addrspace(10) %v to ptr addrspace(11)
  %f = load ptr addrspace(10), ptr addrspace(11) %d, align 8
  call void @julia.own_drop(ptr addrspace(10) %v)
  ret ptr addrspace(10) %f
}

; CHECK-LABEL: @field_deep
; CHECK-NOT: call void @julia.own_drop_deep(
define ptr addrspace(10) @field_deep(ptr addrspace(10) %v) {
  %d = addrspacecast ptr addrspace(10) %v to ptr addrspace(11)
  %f = load ptr addrspace(10), ptr addrspace(11) %d, align 8
  call void @julia.own_drop_deep(ptr addrspace(10) %v)
  ret ptr addrspace(10) %f
}

; an element of the Memory outlives a deep drop
; CHECK-LABEL: @element_deep
; CHECK: call void @julia.own_drop_deep(
define ptr addrspace(10) @element_deep(ptr addrspace(10) %v) {
  %d = addrspacecast ptr addrspace(10) %v to ptr addrspace(11)
  %f = load ptr addrspace(10), ptr addrspace(11) %d, align 8
  %fd = addrspacecast ptr addrspace(10) %f to ptr addrspace(11)
  %fpp = getelementptr inbounds i8, ptr addrspace(11) %fd, i64 8
  %p = load ptr, ptr addrspace(11) %fpp, align 8
  %data = call ptr addrspace(13) @julia.gc_loaded(ptr addrspace(10) %f, ptr %p)
  %e = load ptr addrspace(10), ptr addrspace(13) %data, align 8
  call void @julia.own_drop_deep(ptr addrspace(10) %v)
  ret ptr addrspace(10) %e
}

; the field was forwarded from the store
; CHECK-LABEL: @stored_deep
; CHECK-NOT: call void @julia.own_drop_deep(
define i64 @stored_deep(ptr addrspace(10) %v) {
  %m = call ptr addrspace(10) @make()
  %d = addrspacecast ptr addrspace(10) %v to ptr addrspace(11)
  store ptr addrspace(10) %m, ptr addrspace(11) %d, align 8
  call void @julia.own_drop_deep(ptr addrspace(10) %v)
  %md = addrspacecast ptr addrspace(10) %m to ptr addrspace(11)
  %x = load i64, ptr addrspace(11) %md, align 8
  ret i64 %x
}

; each iteration has its own object
; CHECK-LABEL: @loop_fresh
; CHECK: call void @julia.own_drop(
define void @loop_fresh(i64 %n) {
entry:
  br label %L
L:
  %i = phi i64 [ 0, %entry ], [ %i1, %L ]
  %v = call ptr addrspace(10) @make()
  call void @take(ptr addrspace(10) %v)
  call void @julia.own_drop(ptr addrspace(10) %v)
  %i1 = add i64 %i, 1
  %c = icmp eq i64 %i1, %n
  br i1 %c, label %exit, label %L
exit:
  ret void
}

; the allocation was hoisted
; CHECK-LABEL: @loop_hoisted
; CHECK-NOT: call void @julia.own_drop(
define void @loop_hoisted(i64 %n) {
entry:
  %v = call ptr addrspace(10) @make()
  br label %L
L:
  %i = phi i64 [ 0, %entry ], [ %i1, %L ]
  call void @take(ptr addrspace(10) %v)
  call void @julia.own_drop(ptr addrspace(10) %v)
  %i1 = add i64 %i, 1
  %c = icmp eq i64 %i1, %n
  br i1 %c, label %exit, label %L
exit:
  ret void
}

; x = f(x), where the new object replaces the old one
; CHECK-LABEL: @loop_carried
; CHECK: call void @julia.own_drop(ptr addrspace(10) %x)
define ptr addrspace(10) @loop_carried(i64 %n) {
entry:
  %init = call ptr addrspace(10) @make()
  br label %L
L:
  %i = phi i64 [ 0, %entry ], [ %i1, %L ]
  %x = phi ptr addrspace(10) [ %init, %entry ], [ %next, %L ]
  %next = call ptr addrspace(10) @make()
  call void @julia.own_drop(ptr addrspace(10) %x)
  %i1 = add i64 %i, 1
  %c = icmp eq i64 %i1, %n
  br i1 %c, label %exit, label %L
exit:
  ret ptr addrspace(10) %next
}

; the same, but with the old object used in the next iteration
; CHECK-LABEL: @loop_carried_old
; CHECK-NOT: call void @julia.own_drop(ptr addrspace(10) %x)
define void @loop_carried_old(i64 %n) {
entry:
  %init = call ptr addrspace(10) @make()
  br label %L
L:
  %i = phi i64 [ 0, %entry ], [ %i1, %L ]
  %x = phi ptr addrspace(10) [ %init, %entry ], [ %next, %L ]
  %old = phi ptr addrspace(10) [ %init, %entry ], [ %x, %L ]
  call void @take(ptr addrspace(10) %old)
  %next = call ptr addrspace(10) @make()
  call void @julia.own_drop(ptr addrspace(10) %x)
  %i1 = add i64 %i, 1
  %c = icmp eq i64 %i1, %n
  br i1 %c, label %exit, label %L
exit:
  ret void
}

; a use on only one of the paths after the drop
; CHECK-LABEL: @use_on_path
; CHECK-NOT: call void @julia.own_drop(
define void @use_on_path(ptr addrspace(10) %a, ptr addrspace(10) %b, i1 %c, i1 %e) {
entry:
  %v = select i1 %c, ptr addrspace(10) %a, ptr addrspace(10) %b
  call void @julia.own_drop(ptr addrspace(10) %v)
  br i1 %e, label %use, label %exit
use:
  call void @take(ptr addrspace(10) %b)
  br label %exit
exit:
  ret void
}

; of two drops of the same object, the later one remains
; CHECK-LABEL: @double
; CHECK: call void @ext()
; CHECK-NEXT: call void @julia.own_drop(
; CHECK-NEXT: ret void
define void @double(ptr addrspace(10) %v) {
  call void @julia.own_drop(ptr addrspace(10) %v)
  call void @ext()
  call void @julia.own_drop(ptr addrspace(10) %v)
  ret void
}

; a drop in the scope of a preserve
; CHECK-LABEL: @preserved
; CHECK-NOT: call void @julia.own_drop(
define void @preserved(ptr addrspace(10) %v) {
  %t = call token (...) @llvm.julia.gc_preserve_begin(ptr addrspace(10) %v)
  call void @julia.own_drop(ptr addrspace(10) %v)
  call void @ext()
  call void @llvm.julia.gc_preserve_end(token %t)
  ret void
}

; a raw address, as an integer
; CHECK-LABEL: @integer_after
; CHECK-NOT: call void @julia.own_drop(
define i64 @integer_after(ptr addrspace(10) %v) {
  %d = addrspacecast ptr addrspace(10) %v to ptr addrspace(11)
  %p = call ptr @julia.pointer_from_objref(ptr addrspace(11) %d)
  %i = ptrtoint ptr %p to i64
  %i8 = add i64 %i, 8
  %q = inttoptr i64 %i8 to ptr
  call void @julia.own_drop(ptr addrspace(10) %v)
  %x = load i64, ptr %q, align 8
  ret i64 %x
}

; CHECK-LABEL: @roots_after
; CHECK-NOT: call void @julia.own_drop(
define void @roots_after(ptr addrspace(10) %v) {
  call void @julia.own_drop(ptr addrspace(10) %v)
  call void @ext() [ "jl_roots"(ptr addrspace(10) %v) ]
  ret void
}

; CHECK: ![[MUT]] = !{![[C:[0-9]+]], ![[C]], i64 0}

!0 = !{}
!1 = !{!2, !2, i64 0, i64 1}
!2 = !{!"jtbaa_const", !3, i64 0}
!3 = !{!"jtbaa", !4, i64 0}
!4 = !{!"jtbaa"}
