; This file is a part of Julia. License is MIT: https://julialang.org/license

; An alias of a dropped object can come from a callee, where only the borrow checker knows that it is one.
; LLVM must not move a load through it past the drop.

; RUN: opt --load-pass-plugin=libjulia-codegen%{shlibext} -passes='function(OwnDropPrepare)' -S %s | FileCheck %s --check-prefixes=CHECK,PREPARE
; RUN: opt --load-pass-plugin=libjulia-codegen%{shlibext} -passes='function(OwnDropPrepare,instcombine,OwnDropCheck)' -S %s | FileCheck %s

@g = external global ptr
declare ptr addrspace(10) @alias(ptr addrspace(10))
declare ptr addrspace(10) @julia.typeof(ptr addrspace(10)) #0
declare void @julia.own_drop(ptr addrspace(10))
declare void @use(ptr addrspace(10))

; CHECK-LABEL: @sink_load
; CHECK: load i64, ptr addrspace(11) %d, align 8{{$}}
; CHECK: call void @julia.own_drop(
define i64 @sink_load(ptr addrspace(10) %v, i1 %c) {
  %m = call ptr addrspace(10) @alias(ptr addrspace(10) %v)
  %d = addrspacecast ptr addrspace(10) %m to ptr addrspace(11)
  %n = load i64, ptr addrspace(11) %d, align 8, !invariant.load !0
  call void @julia.own_drop(ptr addrspace(10) %v)
  br i1 %c, label %yes, label %no
yes:
  %r = mul i64 %n, 3
  ret i64 %r
no:
  ret i64 0
}

; CHECK-LABEL: @sink_typeof
; CHECK: call ptr addrspace(10) @julia.typeof(ptr addrspace(10) %m){{.*}} [ "julia.reads_header"() ]
; CHECK: call void @julia.own_drop(
define void @sink_typeof(ptr addrspace(10) %v, i1 %c) {
  %m = call ptr addrspace(10) @alias(ptr addrspace(10) %v)
  %t = call ptr addrspace(10) @julia.typeof(ptr addrspace(10) %m)
  call void @julia.own_drop(ptr addrspace(10) %v)
  br i1 %c, label %yes, label %no
yes:
  call void @use(ptr addrspace(10) %t)
  ret void
no:
  ret void
}

; loads of globals can still move
; CHECK-LABEL: @global
; PREPARE: load ptr, ptr @g, align 8, !invariant.load
define void @global(ptr addrspace(10) %v, ptr %p) {
  %x = load ptr, ptr @g, align 8, !invariant.load !0
  store ptr %x, ptr %p
  call void @julia.own_drop(ptr addrspace(10) %v)
  ret void
}

; a function without drops is not changed
; CHECK-LABEL: @nodrop
; PREPARE: load i64, ptr addrspace(11) %d, align 8, !invariant.load
; PREPARE: call ptr addrspace(10) @julia.typeof(ptr addrspace(10) %v){{$}}
define i64 @nodrop(ptr addrspace(10) %v) {
  %d = addrspacecast ptr addrspace(10) %v to ptr addrspace(11)
  %n = load i64, ptr addrspace(11) %d, align 8, !invariant.load !0
  %t = call ptr addrspace(10) @julia.typeof(ptr addrspace(10) %v)
  call void @use(ptr addrspace(10) %t)
  ret i64 %n
}

attributes #0 = { nounwind speculatable willreturn memory(none) }
!0 = !{}
