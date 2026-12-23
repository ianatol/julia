; This file is a part of Julia. License is MIT: https://julialang.org/license

; RUN: opt --load-pass-plugin=libjulia-codegen%{shlibext} -passes='function(AllocOpt)' -S %s | FileCheck %s
; RUN: opt --load-pass-plugin=libjulia-codegen%{shlibext} -passes='function(AllocOpt,OwnDropCheck,LateLowerGCFrame,FinalLowerGC)' -S %s | FileCheck %s --check-prefix=FINAL

@tag = external addrspace(10) global i8

declare ptr @julia.get_pgcstack()
declare noalias ptr addrspace(10) @julia.gc_alloc_obj(ptr, i64, ptr addrspace(10))
declare void @julia.own_drop(ptr addrspace(10))
declare void @julia.own_drop_deep(ptr addrspace(10))
declare void @take(ptr addrspace(10))
declare void @takeptr(ptr)
declare ptr @julia.pointer_from_objref(ptr addrspace(11))
declare ptr addrspace(10) @make()

; split
; CHECK-LABEL: @split
; CHECK-NOT: @julia.gc_alloc_obj
; CHECK-NOT: @julia.own_drop
; CHECK: ret i64
; FINAL-LABEL: @split
; FINAL-NOT: own_drop
; FINAL: ret i64
define i64 @split(i64 %x) {
  %pgcstack = call ptr @julia.get_pgcstack()
  %ct = getelementptr inbounds ptr, ptr %pgcstack, i64 -12
  %v = call noalias ptr addrspace(10) @julia.gc_alloc_obj(ptr %ct, i64 8, ptr addrspace(10) @tag)
  %d = addrspacecast ptr addrspace(10) %v to ptr addrspace(11)
  store i64 %x, ptr addrspace(11) %d, align 8
  %y = load i64, ptr addrspace(11) %d, align 8
  call void @julia.own_drop(ptr addrspace(10) %v)
  ret i64 %y
}

; removed
; CHECK-LABEL: @dead
; CHECK-NOT: @julia.gc_alloc_obj
; CHECK-NOT: @julia.own_drop
; CHECK: ret void
define void @dead(i64 %x) {
  %pgcstack = call ptr @julia.get_pgcstack()
  %ct = getelementptr inbounds ptr, ptr %pgcstack, i64 -12
  %v = call noalias ptr addrspace(10) @julia.gc_alloc_obj(ptr %ct, i64 8, ptr addrspace(10) @tag)
  %d = addrspacecast ptr addrspace(10) %v to ptr addrspace(11)
  store i64 %x, ptr addrspace(11) %d, align 8
  call void @julia.own_drop_deep(ptr addrspace(10) %v)
  ret void
}

; moved to the stack
; CHECK-LABEL: @moved
; CHECK: alloca
; CHECK-NOT: @julia.gc_alloc_obj
; CHECK-NOT: @julia.own_drop
; CHECK: ret void
define void @moved(i64 %x) {
  %pgcstack = call ptr @julia.get_pgcstack()
  %ct = getelementptr inbounds ptr, ptr %pgcstack, i64 -12
  %v = call noalias ptr addrspace(10) @julia.gc_alloc_obj(ptr %ct, i64 16, ptr addrspace(10) @tag)
  %d = addrspacecast ptr addrspace(10) %v to ptr addrspace(11)
  %p = call ptr @julia.pointer_from_objref(ptr addrspace(11) %d)
  call void @takeptr(ptr %p) [ "jl_roots"(ptr addrspace(10) %v) ]
  call void @julia.own_drop(ptr addrspace(10) %v)
  ret void
}

; escapes
; CHECK-LABEL: @escaped
; CHECK: @julia.gc_alloc_obj
; CHECK: call void @julia.own_drop(
; FINAL-LABEL: @escaped
; FINAL: @ijl_gc_small_alloc
; FINAL: call void @ijl_own_drop(ptr addrspace(10) {{.*}}%v)
define void @escaped() {
  %pgcstack = call ptr @julia.get_pgcstack()
  %ct = getelementptr inbounds ptr, ptr %pgcstack, i64 -12
  %v = call noalias ptr addrspace(10) @julia.gc_alloc_obj(ptr %ct, i64 8, ptr addrspace(10) @tag)
  call void @take(ptr addrspace(10) %v)
  call void @julia.own_drop(ptr addrspace(10) %v)
  ret void
}

; the object with the field is split, and the field is dropped if it is a Memory
; CHECK-LABEL: @deep_field
; CHECK: %m = call ptr addrspace(10) @make()
; CHECK-NOT: @julia.gc_alloc_obj
; CHECK-NOT: @julia.own_drop_deep
; CHECK: call void @julia.own_drop_memory(ptr addrspace(10) {{.*}}%m)
; CHECK: ret i64
; FINAL-LABEL: @deep_field
; FINAL: call void @ijl_own_drop_memory(ptr addrspace(10) {{.*}}%m)
define i64 @deep_field(i64 %x) {
  %pgcstack = call ptr @julia.get_pgcstack()
  %ct = getelementptr inbounds ptr, ptr %pgcstack, i64 -12
  %m = call ptr addrspace(10) @make()
  %v = call noalias ptr addrspace(10) @julia.gc_alloc_obj(ptr %ct, i64 16, ptr addrspace(10) @tag)
  %d = addrspacecast ptr addrspace(10) %v to ptr addrspace(11)
  store ptr addrspace(10) %m, ptr addrspace(11) %d, align 8
  %d8 = getelementptr inbounds i8, ptr addrspace(11) %d, i64 8
  store i64 %x, ptr addrspace(11) %d8, align 8
  %y = load i64, ptr addrspace(11) %d8, align 8
  call void @julia.own_drop_deep(ptr addrspace(10) %v)
  ret i64 %y
}

; no pgcstack in this function
; FINAL-LABEL: @no_pgcstack
; FINAL: call void @ijl_own_drop_deep(ptr addrspace(10) {{.*}}%v)
define void @no_pgcstack(ptr addrspace(10) %v) {
  call void @julia.own_drop_deep(ptr addrspace(10) %v)
  ret void
}
