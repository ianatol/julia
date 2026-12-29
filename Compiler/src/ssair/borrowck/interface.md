# The parts of the borrow checker's core

This file says what each file of this directory gets and has to leave behind, so that they can be written separately. `interface.jl` has the types, with a comment
for each field. What is accepted, and why, is not repeated here. The core is experimental, and proves nothing about a program so far.
`base/sysimg.jl` loads it at the end of the build of Base, and `check_program` accepts no program without it.

One policy holds everywhere: **what is not listed is refused**. A part that does not know what to do makes a refusal or a violation. It never guesses, and it
never leaves something out silently.

## Overview

```
check(world, mi, table) -> Ledger          gate.jl, with tables.jl and kinds.jl    tickets and refusals
lower_all!(L)                              lower.jl                                 L.cfns with operations
solve!(L)                                  solve.jl                                 regions, signatures, usable variables, violations
policy!(L)                                 policy.jl                                more violations, and lints
loop_stores!(L)                            stores.jl                                more refusals
verify(L) -> Vector{Refusal}               verify.jl                                a second look at the solution
account(world, mi, L) -> Vector{Refusal}   account.jl                               a second look at the program
verdict(world, mi, table) -> Verdict       verdict.jl                               all of this, with the errors in a form for `check_program`
```

After `check`, stop if `refused(L)`. After `policy!`, stop if `violated(L)`, and after `loop_stores!` if `refused(L)`. The answer is yes only if both second looks return nothing. `run_check` in
`test/borrowck/core/core.jl` does this, and is the only place that calls all of them.

| file | may use | may not use |
|:--|:--|:--|
| `interface.jl` | `../borrowck_disjoint.jl`, which says which values can be in two types at once. The other checker uses it as well | |
| `tables.jl`, `kinds.jl`, `gate.jl` | `interface.jl` | inferred effects, `CallInfo`, names of functions or modules (but `is_julia_module` says what belongs to Julia) |
| `lower.jl`, `solve.jl`, `policy.jl`, `stores.jl` | `interface.jl`, `kind` | the gate |
| `verify.jl` | `interface.jl`, `kind` | `lower.jl`, `solve.jl`, `policy.jl`, `stores.jl` |
| `account.jl` | `interface.jl`, except `call_operands` and `split_cases`, and `typecheck.jl` | everything else, also `kind`: it has its own |
| `typecheck.jl` | `interface.jl`, except `call_operands` and `split_cases`, and `account_runs_nothing`, `account_in`, `account_larger`, `account_right` and the lists of `account.jl` | the ledger, tfuncs, effects, abstract interpretation (but to get the claims), `typeintersect` for a type |
| `records.jl` | `interface.jl` | |

All are included into one module, so names must not clash: helpers of `verify.jl` begin with `verify_`, those of `account.jl` with `account_`, those of `typecheck.jl` with `typecheck_`, those of `records.jl` with
`record_`. The others share one name space, and each function is defined in one file only. If a file needs a name of Base or of the compiler that `interface.jl` does not import, it has a line `using Base: x` or `using ..Compiler: x`
at the top. The code has to load before much of Base exists: no `Dict`, `sort!`, `@enum`, `@kwdef`, `@inbounds`, string interpolation, or generators and comprehensions with two `for`.
Use `IdDict`, `BitSet`, `str(...)` and loops. No closure may assign a variable that it captures (a test looks for `Core.Box`). `nothing` as a second method for `Union{Nothing,...}` is fine.

## The ledger

A program is a list of bodies. A body is a `FnKey`: a `MethodInstance`, and the arguments that are constants of the type `Symbol`.

* `consts` has a pair `(i, s)` for each operand `i` (1 is the called object) whose inferred type is `Const(s)` with `s isa Symbol`, in increasing order, but not for operands that go into the vararg argument of the method (`i >= nargs` if `isva`).
  The entry point, and the callee of a T_ROW or T_TRUSTED ticket, have `consts == ()`.
* `L.order[1]` is the entry point. A body is added when its first ticket is made, by `add_fn!`, and bodies are looked at in this order, statement by statement and case by case.
* `KFn.ir` comes from `infer_ir`. Nobody changes it. Statement numbers everywhere are those of this `ir`.
* `KFn.maker` is the id of the maker in the table whose method is the method of the body, and whose types fit, or 0.
* If the entry point has no code, its `KFn` has `ir === nothing` and a refusal with `idx == 0`. If another body cannot be read, then the refusal is at the call, and the body is not added.
* **Every** statement of every body has either tickets or one refusal, and never both. So `fn.tickets` covers `1:length(fn.ir.stmts)`, sorted by `(idx, n)`.

| `kind` | statement | `n` | `id` | `callee` |
|:--|:--|:--|:--|:--|
| `T_FORM` | everything that is not a call; calls of `!==`, `>:`; `M.x` for a constant module `M` | 0 | 0 | `nothing` |
| `T_BUILTIN` | call of a builtin | 0 | 0 | `nothing` |
| `T_INTRINSIC` | call of an intrinsic function | 0 | 0 | `nothing` |
| `T_MAKER` | `:new`, `:splatnew` that is only allowed because of the maker | 0 | maker | `nothing` |
| `T_ROW` | call of a method | from 1 | row | the instance |
| `T_BODY` | the same | from 1 | 0 | a body of `L.order` |
| `T_TRUSTED` | the same | from 1 | 0 | the instance |

**Calls.** `call_operands(ir, stmt)` gives the called object and the arguments. It resolves `f(a, t...)`, so a ticket for such a statement is that of `f`: if `f` is a builtin, `T_BUILTIN` with the conditions for these operands. If it returns `nothing`, the call is
refused with `:builtin`. For methods, `split_cases(Any[dispatch_type(o.type) for o in operands])` gives the cases. Case `n` is the `n`-th one: the types of a union are taken in the order of `uniontypes`, and the last operand changes fastest. There may be 16 cases (else `:cases`). A call that is not split has one case with `n = 1`. If one case is refused, the statement is refused.

For each case, with the method `m` that dispatch finds and its instance `mi` (`specialize_method` of the match, for exactly the types of the case):

1. a row with `row.method === m`: `T_ROW`, or a refusal. Fits if `mi.specTypes <: row.types` (else `:types`), if no argument with `MODE_VALUE` has a type of the kind `K_TRACKED` (else `:types`), if all premises hold (else `:premise`), and if `closed` (else `:closure`);
2. `own_meta(m).trusted !== nothing`: `T_TRUSTED`. It is refused with `:not_readable` for a method of Julia itself, which needs a row, and if `walk_code`
   finds something below it for which `trusted` does not speak, see "What is reached below a trusted method";
3. `readable(m) === nothing`: `T_BODY`;
4. a refusal: `:needs` if `m` is in `table.needs`, else `:not_readable`. `sig` is `mi.specTypes`.

`m` is the method of a maker: that is step 3, and the maker only matters for the `new` in its body. Each lookup adds a `Lookup` to `L.evidence`, and each global a `BindingUse`.

**Globals of modules.** `M.x` is a call of `getproperty(M, :x)`. If `M` is a constant that is a module, `:x` is a constant `Symbol`, there is no other argument, and dispatch finds exactly the method `getproperty(::Module, ::Symbol)`
of Base (`MODULE_GETPROPERTY`, the method itself and not its name), then this call is treated like the operand `GlobalRef(M, :x)`, by the same function: the binding has to be constant, with a value that `literal_ok` allows, or a violation if it can change. If
somebody has replaced this method, the call is refused with `:no_method`. `getglobal(M, :x)` has the same rules for `M` and `x`, but is a builtin. If module or name is not known, both are refused (`getproperty` in its body).

A module does not get anywhere else. As an operand it is only allowed as the module of these two calls. A statement whose value is a constant module (a `GlobalRef` or one of these two calls, as in `Base.Iterators.zip`) is only allowed if all its uses are such operands (`only_accessed`).
Otherwise the refusal is `:global` at this statement, or `:operand` if inference has put the module into the call.

**Type parameters.** `Expr(:isdefined, Expr(:static_parameter, i))` is allowed for a type parameter `i` that exists, with a result of the type `Bool`, and has no operation. All other forms of `:isdefined` are refused with `:form`. `Expr(:static_parameter, i)` alone also needs an `i` that exists.

### Functions of the kernel

| function | |
|:--|:--|
| `Kernel(world, table)` | `K.ledger === nothing`. Then `authorize!` works for one statement, and does not add bodies anywhere. Tests use this |
| `readable(m)` | `nothing`, or a refusal `:not_readable` with one of the texts `NOT_READABLE_*` as detail |
| `kernel_ir(K, key)` | the code, or a refusal: `:inference`, or `:native` if inference can be wrong about this code |
| `authorize!(K, fn, idx)` | the tickets of one statement, or a refusal. It only reads `fn`, and has no effect but on `K.ledger` |
| `check(world, mi, table=ROW_TABLE[])` | the ledger. It never throws for a program |
| `is_julia_method(m)` | in `interface.jl`. A method that Base, Core or the compiler had when Julia was built (`freeze_methods!`). One that somebody adds later with `@eval Base` is one of the user |
| `is_julia_module(mod)` | in `interface.jl`. Base, Core and the compiler. All rules about "types of Base" use it, and `account.jl` has its own copy |
| `kind(t)` | `K_PLAIN`, `K_SHARED`, `K_TRACKED`, for a type or an element of the lattice |
| `any_bits(T)`, `literal_ok(x)` | sections 5.3 and 3.4 of the plan |

A constant (a literal in the code, or the value of a `GlobalRef`) of the kind `K_TRACKED` is allowed by the gate, and becomes a violation in `lower!`. All other constants need `literal_ok`.

`refusal(idx, phrase, detail, sig)` is the only way to make a refusal. `PHRASES` is the closed list. A refusal with the phrase `:bounds` is reported under the rule `bounds`, all others under `unsupported`.
`@inbounds` in a body of Julia itself is `:form`, as the program did nothing wrong. It is refused also where inference finds that the statement is never reached.

## Rows

A test makes a table by hand and passes it to `check(world, mi, table)`; `run_check(f, types, table)` does the same. `ROW_TABLE` is only for the compiler.

```julia
m = which(size, (Vector{Int},))
r = mkrow(1, m, Tuple{typeof(size),Vector{T}} where T, L_READ, (:borrow,), :static; below=Method[...], foreign=[("memmove", false)])
t = RowTable([r], Maker[], Need[])
```

`mkrow` takes the notation of the records, in which argument 1 is the first one after the called object. In a `Row`, position 1 is the called object. `test/borrowck/core/corpus/rows1.jl` has the rows and makers of
stage 1 as test data (`stage1_table()`). They are not audited. `core_table()` in the same file is the table of the audited records in `base/borrowck_audit.jl`, see Tests.

* `row_mode(r, i)`, `row_group(r, i)`: for operand `i`, also for varargs.
* `L_READ` needs `ret` `RET_STATIC` or `RET_NONE`, and `L_RELEASE` needs `RET_NONE`. `L_MOVE` has one argument with `MODE_V`, and `ret` is `RET_NEW`.
* Premises: `(P_ANY_BITS, i)` holds if operand `i` is, or has as its type, an `Array{T}` with `any_bits(T)`. `(P_IN_HANDLER, _)` holds if the statement is only reached through a handler, before the `:pop_exception` of it. `(P_COUNTABLE, i)` holds if operand `i` is a `OneTo{Int}`, or a `UnitRange{Int}` of which inference knows the first number, and this is not `typemin(Int)`: then the range has less than 2^64 elements, and `length` gives their number or a negative one. `(P_NO_REFERENCE, i)` holds if the type of operand `i` is a plain type (`isbitstype`). `P_LENGTH` and `P_STATE` never hold.
* `closed`: the methods that are reached from the instance have to be in `below`. One that has a row itself is not entered, and this row has to have no premise unless its method is in `needs`.
* `foreign` has the names as in the first argument of `:foreigncall`, as text (`"(:memmove,)"`), and `true` if it may run Julia code. Only `false` is accepted.
* `globals`: each global in the code of `method` and of `below`, whether it was a constant when the row was made, and its value. `mkrow` fills it. See "What is compared at each check".

There is no way to say that a call is harmless although it cannot be followed, or that a call is never reached. (Records had `listed` and `dead` for this. A record with one of them is refused.) If a row cannot be made because of such a call, its method is no row.

### Records

`base/borrowck_audit.jl` only has calls of these three functions, with literals, types and names as arguments. `records.jl` reads them.

```julia
audit(; id::Int, stage::Int, mod::Symbol, name::Symbol, file::String, line::Int, types::Type, lowering::Symbol, modes::Tuple, ret, premises=(),
      claim::String, visible::String, after_throw::String, unsafe=(), promises=(), needs=(), foreign=(), inv=(), fp::UInt64, below=(), env=(),
      tests::Symbol, by::String, second::String)
maker(; id, stage, mod, name, file, line, types, makes::Symbol, invariant::String, fp, by, second)
needs(; mod, name, file, line, types, text::String)
```

`lowering` is `:call`, `:read`, `:release` or `:move`. `premises` are pairs like `(:any_bits, 1)`. `needs` and `foreign` have a reason for each entry: `"key" => "reason"`. `below` and `env` are pairs of a string and a fingerprint.
The method is one of the function that `types` calls, in this `file`, with `types <: m.sig` and the fingerprint `fp`. If that is not exactly one, the record makes no row. `row_table(records, world, why)` returns the table, and never throws because of a
record. Ids are unique over rows and makers.

### Types as values

A call is looked up for the types that dispatch uses, and code is read for exactly these types. For a type `X` as an argument, this is `Core.TypeEgal{X}` (`Core.TypeofBottom` for `Union{}`), and not `Type{X}`: `f(x::T) where T` called as `f(Int)` runs with `T === DataType`.
So `dispatch_type(t)` is `widenconst(t)`, and `FnKey`s of bodies and rows have such types. An entry point has to have them too. `Tuple{typeof(f),Type{Int}}` is refused.

`Type{X}` as the type of an operand only says that it is a type equal to `X`, which can be another object. Inference then believes that `T` is `Type{X}`, which it never is, and what it says about the call is wrong. So **an operand of a call, `:new` or `:splatnew` of whose type
this is all that is known is refused** (`:not_concrete`). `is_vague_type(t)` tells it, and `account_unsure(t)` is the same question, asked by the audit in its own way:

* `Type`, `Type{X}`, `Type{<:X}`, also in a union, below a `where`, or as a bound of a type parameter;
* a tuple type with such an element, on any level, also in `Vararg` or `PartialStruct`, as the type of a tuple is made of the types of its elements: `(Int, 1)` is a `Tuple{DataType,Int}`.
* Not `Vector{Type{Int}}` or another struct: there the parameter is a part of the type of the object. But what is read from it is such an operand.
* `DataType`, `UnionAll` and `Union` are concrete, and right, but a call that can reach a method with a type parameter is refused (see "Shapes of code that are refused"). In code that is only walked through (below), `Type` alone is right as well: inference makes no `T` of it.

### Native code

The compiler does not make code for each type of an argument. For `@nospecialize`, for a function that is only passed on, for many varargs, and for types in tuples, it infers and compiles the method for a wider type (`get_compileable_sig`), and calls that. In this code, types can be known less than in the code
that the kernel has read, and then the compiler makes the mistake above, where the kernel could not see it. The same happens if inference replaces the types of a method that calls itself by larger ones, as they grow (`limit_type_size`). Hence (phrase `:native`, rule A12):

* `widened` looks at the native signature of each body and row. If it is another one, it goes through this code and what it reaches (at most `MAX_BODIES`), and refuses it if a type that is not known is an operand of a call. This is also so for builtin functions, as inference has wrong results for some of them (`fieldtype`).
  There are two exceptions: `apply_type` with a type parameter whose bound says nothing about types of types, and `===` if inference does not have the result. Calls that can reach more methods than inference looks at are left out, as it knows nothing about them. (The limit is that of the function, and for keyword
  arguments that of the function that `Core.kwcall` calls.)
* `growing_recursion` refuses a program in which a method reaches itself again with types that `limit_type_size` would replace, compared with the call before, or with the signature of the method if there is another method between them. So also types that get smaller are refused in the last case, if they are more complex than the signature.
  This is about all code that was looked at: bodies, rows, native code, and what is below trusted methods.

### What is reached below a trusted method

`trusted` is the word of the author for what the method does. It is not one for what the compiler makes of it. `walk_code` goes through the code of the method and all that it calls, and refuses the call of the trusted method (`:not_readable`) if there is

* a method that is not one of Julia itself and has a promise about its effects: `@assume_effects` for the method or for a statement, also for `@ccall`, where it is a part of the calling convention. The compiler could remove or share the call;
* a generated function, or a method without a source, that is not one of Julia;
* **a call of which it is not known what it runs**, as there could be a promise. For `f(x...)` with unknown elements this is the function with any arguments, and `iterate`. A function (each object, as each can be one) that is an operand of a builtin function like `invokelatest` or `finalizer`, or of a C function, is taken for
  called with any arguments;
* a call with a type that is not known, or code about which inference can be wrong: the result of the trusted method has the type that inference says;
* a method of the program that a method of Julia with a promise calls: `T[x]` promises that it has no effect, and calls `convert(T, x)`. Promises of Julia are only believed for methods of Julia;
* a call of a function of which the compiler has its own idea (`!==`, `>:`, `UnionAll`, `KeyValue.get`, ...) that can find a method of the program (`known_to_compiler`);
* `invoke`, `invoke_in_world` and all other builtin functions that can call something that dispatch does not find in this world: a `Method` that was replaced, one of another table, a `CodeInstance`. Only those in `CALLING_BUILTINS` are followed;
* an intrinsic function that is not listed (`llvmcall`, `cglobal`, `atomic_pointermodify`);
* a C function that is not listed (`QUIET_C_FUNCTIONS`, `ACCOUNT_C_FUNCTIONS`). Each other one could run code of the program: it can have got a pointer to it as a `Ptr{Cvoid}`, a number or a text, or in an earlier call. So **a trusted method cannot call a C library of its own**;
* a `try`. The compiler leaves out a handler if it thinks that nothing throws, and it can be wrong. Checked code does not rely on what a handler does, but the author of a trusted method can, and is right to.

So a trusted method cannot use much: `println`, `string`, `sort`, tasks and locks are refused, and since A13 is there also `push!`, `copyto!`, `Dict{Int,Int}` and `GC.@preserve v pointer(v)`, for which it has no rules. `unsafe_load`, `unsafe_store!`, fields, arithmetic, and calls of other methods are fine.
All that these walks look up is evidence too.

### Calls and objects that are not what they seem

* A program can define a method for the types of an opaque closure or a builtin function. It never runs, as such an object has code of its own. So a call of one is not looked up at all (`found_by_dispatch`, `account_dispatched`): it is refused, also if the object may be one behind a larger type like `Function`.
* `new` of a type of the program is only allowed in a constructor that stands in its `struct`, or the body of one with keywords (`makes_own`, `account_constructs`), as a trusted function may rely on what the constructors make sure of. Lowering calls the argument for the type `#ctor-self#` there. A program that writes
  this name itself says that its method is a constructor. The types of closures have no constructor. As a struct of a program can have a name like `#F`, a type only counts as that of a closure if lowering can have made it: each field is a `Core.Box`, or its type is a parameter with the name of the field and `_type`
  (`is_closure_type`), and no method is a constructor of it (`account_closure`). So a closure with a variable that was declared with `@nospecialize` is refused. A struct whose name, fields and parameters are all written like this, and that has no constructor but a function inside of the `struct` that uses `new`, would still count as a closure. This says nothing about an object that a program is given, or that is a constant: it was made by code that is not checked.

* **No value is a pointer**, or an object with one (`holds_pointer`, A14): not a result, an argument or anything else. A pointer keeps nothing alive, and the rules that say how long it is valid belong to a later stage. This goes by the type: parameters for types of Julia (each array has a pointer inside, which only Julia uses), and
  all fields for types of the program, also for a mutable handle that only trusted methods look into. An abstract type can hide one, but to use it, code needs a value with the type of the pointer. A trusted method that puts a pointer into a field or element of an abstract type, or hands it out as a number, is not noticed.
* `isa` and `typeassert` need a type that is known (`B_TEST`, A14). The compiler can find out later which type it is, for example when a `Ref` is replaced by what is in it, and take a wrong intersection that nobody has tested.
* A mode for an argument whose declared type never has a tracked reference is a violation, as the contract says (`needless_modes!`, `verify_modes`). It would have no effect, and a program that gives a handle away twice would be accepted.

### Where inference is not to be believed

The kernel and the audit both take types from inference. `infer_ir` gives no code if one of these things, which are wrong or not modelled in Julia itself, can matter. It is the only way to code, for bodies, rows, native code and below trusted methods, and the audit has the same function, so here it is no second opinion. The second opinion is `typecheck.jl` (A13), see "What `typecheck` tests":

* **Shapes of code**, see the next section.
* **What the compiler runs.** If it knows the arguments of a call and that there are no effects, the compiler runs the function and has a constant, or it goes through the optimised code of the function with what it knows. The check may not run a program that is not checked. But then the compiler knows more than what was tested, and with this it can
  make each of its mistakes again. So the interpreters that stand for the compiler write down each such call (`Evaluated`), and if the check does not know the result as well as the compiler can, the program is refused. A method with a signature is no exception: `_borrowck_guard` does not change what the compiler thinks of it. `Core.donotdelete()` in its body does: the
  compiler never runs such a method. Methods of Julia that only reach methods of Julia (`only_julia`, by the edges of inference) are run as the compiler does it, so that what comes out is a claim like others: A13 has to confirm it by its own rules, like all others.
  What was inferred for the constants of a call is forgotten before each body, or the second one that needs it would not be looked at (`forget!`).
* **Intersections.** `typeintersect` can be too small. Where a value gets a smaller type by `isa`, `typeassert`, `===`, `Core.ifelse` or `new`, `meets` tests with subtyping alone that no value is lost, and refuses if it does not know. The same is done for the types with which a method is found, if these are not exact.
* **Type parameters.** For `x::Tuple{Type{T}}` and the argument `(Int,)` there is no `T`, but inference takes it for defined. `parameters_known` refuses methods that use a type parameter and have a `Type{T}` anywhere but as the type of an argument, `where` of the type itself not counted (`hides_type`).
* **The source.** A macro can put any object into it. `lowered` refuses a source in which one that belongs to lowering or the compiler (`GotoNode`, `GotoIfNot`, `ReturnNode`, `EnterNode`, `NewvarNode`, `Argument`, phi nodes, ...) stands where lowering never puts it, a `return` without a value, and a place in the code that does not exist.
* **Constant arguments.** The body for a constant `Symbol` may not have a larger result than the one without it, as the compiler keeps the other result then.

### Shapes of code that are refused

The compiler has mistakes that this checker does not try to predict. An earlier version asked for each `try` if the compiler would be right about it, and each round of attacks found another way in which it was not. So now the shape itself is refused, wherever it stands: in checked code, in code of Julia
below a row or a trusted method, and in native code. `wrong_shape` does this in `infer_ir`, and `account_shape` (A15) in the audit, for each body that A13 looks at. They were written in different ways, and `joined.jl` switches the first one off to see that the second one finds each shape alone.

| shape | what goes wrong |
|:--|:--|
| a `try`, also one that inference takes for dead | inference does not know that a stack can overflow or that there may be no memory, and leaves out a handler or has a wrong idea of a variable. The optimiser deletes edges in a `catch`, and a loop there ends too early |
| a variable that has no value on some way to a place where it is used | it can get the value of another way |
| a variable, or what a method returns, that is a computed `Bool` in one case and something else in another one | the optimiser replaces `v isa T` or `v === x` by a variable, and mixes it up with `v` if `v` can be the result of this test. `true` and `false` as constants of the source are no such result |
| the same for a part of a tuple or of another object, for what is stored in a field that is not declared as `Bool`, for `Core.ifelse`, and for the result of a call that can reach several methods | the optimiser takes objects apart, and puts the code of methods in the place of calls, before it makes this mistake. So the variable that gets mixed up may not be in the code that the checker reads |
| a `DataType`, `UnionAll` or `Union` that is not known, as an argument of a call that can reach a method with a type parameter | inference takes `T` in `f(::T, ::T) where T` for `DataType`, but for the types `Int` and `Real` as arguments it is `Type` |
| an intrinsic function with a `Float16` or `BFloat16` | there are several ways to compute it, with other bits |

One more is not a shape of one method, and has a part of its own: `loop_stores!` (stores.jl), and A16 in the audit.

**References that are stored in a loop.** When a reference is stored in an object, the collector has to be told if the object is old. LLVM's pass `JuliaLICM` moves this message in front of a loop if the object and the reference are the same in each round
(JuliaLang/julia#65995). A collection in the loop then makes it useless, and what is stored is freed while it can still be reached. If the store is not reached at all, for example because it is in a branch, then the object need not even exist, and the message reads a header at a random place. So a store that
can run more than once is refused, unless the object or the reference was surely created since the last time. `stores.jl` asks for the loops of the code, `A16` asks if there is a way from the store back to it that does not go through the statement that creates one of the two.

* A store is a `setfield!`, or a call of a row or trusted method that may change one operand and gets another one that it can keep. What is stored without a reference (a number in an `Array{Int}`) is none, but a number in a field of a type like `Union{Int,Vector{Int}}` is one, as it gets a box.
* It can run more than once if it is in a loop, if a call by which the program gets there is in one, or if there is recursion.
* Created is what `new` makes for a mutable type, and the result of a call of a body or row that returns an object of its own. A tuple or another immutable object is never created anew, as it can consist of the same references.
* If object and reference are arguments, then the callers are asked. With recursion the answer is no.

This is about mistakes that are known, and about the code that the checker reads. What the optimiser makes of it later, and a mistake of the compiler in any other code, is not looked at, see "assumed" below. The parts behind these rules (operations with a handler in the solver, phic nodes in `typecheck.jl`, the premise `P_IN_HANDLER` and with it the row of `rethrow`) are still there, and are tested with
`without_shapes` of `core.jl`, but no program gets there. What the shapes cost: of the safe programs of the tests, one (`s_try`).

Not refused, and not wrong in memory: a program that the compiler never finishes to compile, one that gets slower code, and one that ends with an error of dispatch.

### What is reached below a row


`closed`, and A4 in the audit, follow each call in the code of the row for the types of the instance. If the types in a call are not concrete, all methods that match are followed, at most `MAX_REACHED`, and each has to be in `below` or has to have a row. Refused are: a call of something that is not known, a call for which a
type is not known (above), a builtin function that is not in `QUIET_BUILTINS`, an opaque closure, and `f(x...)` if the elements of `x` are not known. What was found is evidence, also that there was no method, so a method that is defined later is noticed.

`(x...,)` for an array or a tuple calls nothing, so it is only looked at what `x` is. An argument that is a constant `Symbol`, like the name in `x.field`, is one in the method that is called too: each walk goes through `(method, names)` (`FnKey`), and not through the method for all names,
as `x.name = y` could convert `y` to anything then. A13 looks at the same code (`typecheck_method`), and reports each wrong type in it.

The code is that after inference. A branch is only left out if inference has seen that it is not taken. For `reinterpret(UInt, ::Int)` it sees this as Base has inferred `isprimitivetype(UInt)`. If a method of a user makes this result invalid, the branch with `_reinterpret` is there again, and the row is
refused, although it may still be right.

### What is compared at each check

A row is made once, but a check has a world of its own. In both walks, each time:

| | |
|:--|:--|
| methods | found again in the world of the check, and compared as objects with those of the row |
| globals | `row.globals`: a global that was a constant has to be a constant with the identical value, one that was not may not have become one. The gate uses the partitions of the binding in the world of the check, which are evidence. The audit asks for the binding in that world, and also tests that each global in the code is in the list |
| types of the instance | against `row.types`, and the premises |

The text of `foreign`, `needs` and `unsafe` was compared with the code when the table was made, and relies on the code of a method object, which does not change.

What remains an **assumption**, and is compared only when the table is made or not at all:

* Nobody changes a `Method`, a `CodeInfo`, a `DataType` or a binding in place (`setfield!` on objects of Core, `ccall`s into the runtime). This replaces what runs and leaves no trace in a world. The fingerprints would only show it when a table is made again.
* The contents of an object behind a constant, if it can change. The value is compared with `===`.
* The functions of the C runtime, builtins and intrinsic functions are those of the Julia for which the records were written, and native code does what the source says in its world.
* The results that inference has in its cache for the native interpreter are right for their world.
* The signatures of trusted methods, and what the readers of a record wrote.

## Functions and operations

`lower_all!` fills `L.cfns`: first one `CFn` for each body, with the same number, then one for each different `(callee, row)` of tickets that become a call, in the order in which they are first used.
`fn.cfn === L.cfns[fn.number]`.

| `CFn` | of a body | of a row | of a trusted method |
|:--|:--|:--|:--|
| `status` | `:checked`, or `:library` for methods of Base and Core | `:trusted` | `:trusted` |
| `row`, `reason` | 0, `""` | the id, `"row"` | 0, the reason |
| `argtypes` | `widenconst` of `ir.argtypes` | the parameters of `mi.specTypes` | the same |
| `annotated` | `own_meta(m) !== nothing` | `false` | `true` |
| `blocks` | at least one | none | none |

So a body with varargs has one parameter for all of them, a tuple, and the caller makes this tuple with a `copy`. The function of a row or a trusted method has one parameter for each operand.

**Variables.** A value has a variable if and only if its type has the kind `K_TRACKED`. Plain and shared values have none, and stand as `0` in the arguments of a call. (That is enough before stage 4: shared objects never change, so a use of them cannot be wrong.)
A value that is represented by its **parts** has no variable of its own. This is so for each concrete immutable type with 2 to 16 tracked leaves in at most 5 levels, but not for arguments of annotated methods, varargs, and the arguments and results of rows and trusted methods.
 A body whose argument `i` is given by its parts has `params[i] == 0`, and further parameters with `origin == i`. Only bodies without `own_meta` have such arguments.

**Meaning.** A region is a set of objects. References only lead from an object to objects of its region, or to shared ones.

| operation | |
|:--|:--|
| `alloc D V...` | a new object that refers to anything in `V...`. Also an unknown value without tracked references |
| `copy D V...` | one of `V...`, or an immutable value that consists of them |
| `load D V` | anything that can be reached from `V` |
| `store V X` | an object that can be reached from `V` now refers to something of `X` |
| `read V`, `write V` | plain data of the objects in `V` |
| `call D F V...` | |
| `release V...` | the objects in the regions of `V...` are given up |

**What each statement becomes.** `V` is the variable of the operand, `D` that of the result. An operation with an operand that has no variable is left out, unless something else is said. All operations have the `idx` of the statement, and `n` of the case if it is about a case. The operations of a `PhiNode` have the number of the basic block from which control comes as `n`.
Each statement is translated exactly once, also in code that cannot be reached. A statement with a `D` always defines it: `alloc D` comes last if nothing else in the table does.

| ticket | operations |
|:--|:--|
| `PhiNode` | `copy D V` at the end of each predecessor, or `alloc D` if the value has no variable or is not defined. If one phi node of a block uses another one, through temporary variables |
| `PiNode`, `SSAValue`, `Argument`, `typeassert`, `Core.ifelse`, `Core.compilerbarrier`, `PhiCNode`, `UpsilonNode` | `copy D V...`; `alloc D` if there is no `V` |
| `ReturnNode` | the end of the block, with `retv = V` and `retidx`. Without a value: `TERM_THROW` |
| `===`, `!==`, `<:`, `>:`, `isa`, `typeof`, `nfields`, `isdefined`, `throw`, `Core.donotdelete` | `read V` for each operand, from left to right |
| `getfield` | `load D V`, or `read V` if there is no `D`; or a part |
| `setfield!(x, f, y)` | `store V(x) V(y)`, or `write V(x)` if `y` has no variable. Then `copy D V(y)` or `alloc D`, if there is a `D` |
| `tuple`, `:new`, `:splatnew` of an immutable type | `copy D V...`, `alloc D` if there is no `V`; or parts |
| `:new`, `:splatnew` of a mutable type | `alloc D V...` |
| `:the_exception` | `alloc D` |
| a constant of the kind `K_TRACKED`, as a statement or as an operand | the violation `shared_state`, and `alloc D` |
| `T_ROW` with `L_READ` | `read V` for each operand |
| `T_ROW` with `L_RELEASE` | `release V...` of the operands with `MODE_V` |
| `T_ROW` with `L_CALL`, `L_MOVE`; `T_BODY`, `T_TRUSTED` | exactly one `call`. `D` is left out if the callee has `RET_NONE`; then `alloc D` follows |
| all others | nothing |

The cases of a call follow each other in one block. (If two cases take the same variable, this is a wrong refusal.) If a row or a trusted method says that its result is `static`, but there is a `D`, then this is the violation `unsupported`.

**Blocks.** All operations of a block have the same handler, which is the first block of the `catch` code, so a basic block may become several. Edges to a block with phi nodes from a block with several successors get a block of their own. Block 1 has no predecessor.

**Signatures of the callee.** For a row, `params[i] != 0` if operand `i` is tracked, `mode[i] == row_mode(r, i)`, and `group[i]` is the first tracked operand with the same `row_group`. The result is `RET_NONE` for `RET_NONE` and `RET_STATIC`, `RET_NEW` for `RET_NEW`, and for a group the first tracked
operand of it, or `RET_NEW` if there is none.

For `@own`, `meta = own_meta(m)`. Each name in it has to be exactly one of `meta.slots`, which are the arguments in order, and else there is the violation `signature`. The same violation is for a name that is there twice, and for an unknown mode. (`self` has no meaning here: the macro replaces it.) Without a mode, an argument is `:borrow`. `x=into(y)` joins the groups of `x` and `y`,
with the stronger mode of both, and at least `MODE_M`. Arguments that are not tracked have no group. `x=into(y)` has no effect if `x` is not tracked; if only `y` is not tracked, it is the violation `signature`. For a trusted method with varargs, the mode of the last slot is that of all further operands, which are one group.
The result: `:fresh`, or nothing, is `RET_NEW`; a name is the group of this argument. If it is not tracked, but the result is, this is the violation `signature`; `:static` is `RET_NONE` for a trusted method.

A **body** has `RET_NONE` if and only if no `ReturnNode` returns an operand of the kind `K_TRACKED`. Otherwise `:static` is the violation `signature`, and the rest is as above.

## The solution

`solve!` sets `Var.parent`, `Block.usable`, for functions with `annotated == false` also `group`, `mode` and `ret`, and adds violations. It does not change operations, or functions that are annotated or trusted. Two regions of an annotated function that become one are the violation `signature`. Signatures that nobody wrote
are the weakest ones with which the body satisfies the rules: modes only rise from `MODE_B`, groups are only joined, and a result is `RET_NEW` unless it is in the region of a parameter.
If a function that nobody annotated returns several values with `RET_NEW`, they are in one region.

`usable` is the largest solution: a variable is usable at the start of a block if it was defined, and not given up, on each way there. All variables for a block that cannot be reached. Violations are found with the rules R below. Which rule is reported: R1 and R9 and R10 are `use_after_move`, R3 `read_only`, R4 `not_owned`, R7 `aliased_arguments`, R8 `signature`.
R9 and R10 cannot be broken by the largest solution; what comes out is that a variable is not usable later.

### What `verify` tests

`verify(L)` finds nothing out by itself. It goes through each function once, with the regions, modes and usable variables that are claimed. It returns refusals with the phrase `:solution`, and a detail that starts with the code of the rule, a space, and the name of the
function: `refusal(op.idx, :solution, "R3 main#1: ...")`. `verify_rules(L)` tests S and R, `verify_links(L)` tests C. If a rule S is broken, `verify` returns only that, as the others rely on it. It never throws, whatever the ledger is, as long as the types of the fields are right.

**S, the form.** For each function `c`:

* **S1** `L.cfns` is not empty, `L.cfns[i].number == i`, `status` is one of the three, and the first function is not `:trusted`.
* **S2** Following `parent` from any variable ends at a variable that is its own parent.
* **S3** `params`, `group`, `mode`, `origin` have the same length. Variables in `params` exist, and none is there twice. Where `params[i] == 0`: `group[i] == 0` and `mode[i] == MODE_VALUE`. Else: `group[i]` is the first `j` for which `params[j]` is in the same region, and `mode[i] == mode[group[i]]` is `MODE_B`, `MODE_M` or `MODE_V`.
* **S4** `ret` is `RET_NONE`, `RET_NEW`, or an `i` with `group[i] == i`.
* **S5** `:trusted` functions have no block, all others have one. Successors and handlers are blocks, and not block 1. `TERM_GOTO` has a successor, the others have none. Only `TERM_RET` may have a `retv`, which is a variable.
* **S6** `usable` only has variables. In block 1 it is exactly the set of parameters.
* **S7** Operations have the shape of the table above: a known kind; `dst != 0` for `alloc`, `copy`, `load`, and `dst == 0` for `store`, `read`, `write`, `release`; any number of operands for `alloc`, one for `load`, `read`, `write`, two for `store`, at least one for `copy` and `release`; `fn` is a function for `call`, and 0 for others.
  All operands and results are variables, except that those of `call` can be 0.

**R, the rules.** `ρ(v)` is the region of `v`. The mode of a region is that of the parameters in it. A region is **owned** if it has no parameter, or `MODE_V`. It is **writable** if it is owned, or has `MODE_M`. `U` starts as `usable`. An operation first needs what the table says, then removes regions from `U`, then `D` is added to `U`.

* **R1** All operands, and `retv`, are in `U`.
* **R2** `alloc`, `copy`, `load`: each `ρ(V) = ρ(D)`. `store V X`: `ρ(V) = ρ(X)`.
* **R3** `store V X`, `write V`: `ρ(V)` is writable. `call`: so is the region of each argument whose parameter has `MODE_M`.
* **R4** `release V...`: each `ρ(V)` is owned; all of them are removed. `call`: so is the region of each argument whose parameter has `MODE_V`, and it is removed.
* **R5** `call`: as many arguments as parameters, and 0 where the parameter is 0. (0 is right for any parameter.)
* **R6** `call`: arguments of one group are in one region. If the callee returns a group, `ρ(D)` is the region of its arguments, or any region if all of them are 0. If it has `RET_NONE`, `D` is 0. (`D` can be 0 in any case.)
* **R7** `call`: arguments of two groups are in two regions, unless both have `MODE_B`.
* **R8** `retv != 0`: with `RET_NEW`, `ρ(retv)` is owned; with a group, `ρ(retv) = ρ(params[ret])`; with `RET_NONE` this is wrong. (`retv == 0` is right for any function.)
* **R9** At the end of a block, `usable` of each successor is a subset of `U`.
* **R10** In a block with a handler: `usable` of the handler is a subset of `U` at the start of the block, and after what each operation removes, before `D` is added.

**C, the connection.**

* **C1** `L.order` is not empty, and `L.order[1].key === L.entry`. For each body `fn`, number `i`: `fn.number == i`, `L.cfns[i].key === fn.key`, `fn.cfn === L.cfns[i]`, not trusted, `row == 0`. All further functions are `:trusted`.
* **C2** A trusted function with a row: the row is in `L.table`, has `L_CALL` or `L_MOVE`, `row.method === key.mi.def`, `key.mi.specTypes <: row.types`; `params`, `mode`, `group` and `ret` follow from it as above. Without a row: the method has `own_meta(m).trusted !== nothing`, and they follow from that.
* **C3** For each body, the `call` operations and the tickets `T_BODY`, `T_TRUSTED`, and `T_ROW` with `L_CALL` or `L_MOVE` belong together one by one: `(op.idx, op.n) == (t.idx, t.n)`, `L.cfns[op.fn].key === t.callee`, `L.cfns[op.fn].row == t.id`.
* **C4** For each body: `argtypes` are `widenconst` of `ir.argtypes`; the first parameters have `origin[i] == i`, and a variable if and only if the type is of the kind `K_TRACKED` and there are no parts for it; further ones have the origin of an argument. `ret == RET_NONE` as said above (for an annotated function this counts as C5).
* **C5** `annotated == (own_meta(m) !== nothing)`. If so, there are no parts, and `mode`, `group` and `ret` follow from the signature.

* **C6** The operands of a call operation are those of the statement: 0 stands only for an argument whose type is plain or shared, and the end of a block with a result belongs to a `ReturnNode` whose value
  has the kind `K_TRACKED` if and only if `retv != 0`.

`C0` is an exception inside of `verify`. It is a refusal like the others.

What `verify` cannot see: whether an operation is missing or belongs to another statement (this is A9 of `account`), whether a variable is that of the right operand (A11; C6 only sees one that is missing), whether the blocks are those of the code (A10), and whether a trusted function or a row does what it says.

### What `account` tests

Section 9 of the plan has the rules A1 to A9. It is only asked if there are no refusals and no violations, and returns refusals with the phrase `:accounting`, and a detail that starts with the code, a space and the name of the function: `"A2 f#1: ..."`. It makes a `KernelInterpreter` of its own and calls `infer_ir` with the same keys, which gives the same statements with the same numbers.

* A14: no value is a pointer or has one in it (`account_pointer`), and `isa` and `typeassert` have a type that is confirmed as a constant. This is a list of its own, not that of the gate.
* A15: no code that can run, checked, native or below a trusted method, has one of the refused shapes (`account_shape`).
* A16: a store that can run twice stores another reference, or in another object, each time (`account_stores!`).
* A5: no constant of the kind `K_TRACKED` occurs, since that is a violation, which would have ended the check before.
* A8: also a trusted method has no promise about effects itself. A3: it does not belong to Julia.
* A2: `:isdefined` is only right for a type parameter that exists, with a result of the type `Bool`.
* A1, A5: `M.x` has the ticket `T_FORM`, and `getproperty(::Module, ::Symbol)` has to be the method of Base, from a list of its own. The global then has to be allowed as an operand. A constant module as any other operand is an error of A5.
* A3: also the globals in the code of a row and below, see "What is compared at each check".
* A4: goes on with the row of a method below, if it has one for these types, as `closed` does.
* A1, A6: a call or a new object with a type that is not known. A12: native code that is wider than what was read, types that grow in a recursion, and all below a trusted method (`account_reach`). This is a walk of its own, but it was written by somebody who knew that of the kernel.
* A9: the operations with the `idx` of a statement are at least those in the table above. The operations of all blocks together count. A value that may be represented by parts is not looked at.
* A10, which the plan does not have: the control flow. An event is a statement with operations, a `return`, or the phi nodes of a block for one way to it. For each place where an event stands in the blocks, each event that can
  come next in the code can come next there, a statement in a `try` can go to its handler, and the block of an event has a handler if and only if the statement has one.

* A13, which the plan does not have: see "What `typecheck` tests". All other rules of the audit use the types that it has confirmed, and not those of inference.
* A11, which the plan does not have either: the operands. Each variable in an operation stands for the value of a statement or for an argument: that of the statement (or the parameter) that defines it, and if this is only a step of the same statement, that of which it was made.
  These have to be operands of the statement of the operation, at the right place: for `setfield!` the object and the new value, for `Core.ifelse` the last two operands, for a call the operand of this parameter in this case, for a phi node
  the value for this edge, for a `return` the value. Each tracked operand has to be there, and the result of a statement with a call has to come from this call. A variable with an unknown origin is an error. Limits: variables that are parts of one value, or elements of one splatted tuple, are not told apart, as they have the same
  origin.

`account_freeze!()` and `freeze_methods!()` have to be called once, at the end of the build of Base (these files do it when they are loaded). Without the first one, each row fails with A3, and without the second one, all methods count as those of a user.

### What `typecheck` tests

`infer_ir` tests for the ways in which inference is known to be wrong. `typecheck.jl` does not need to know them. All that inference says is a **claim**: the type of each statement, what a method returns, and that a branch, a handler or a statement is dead. It does not infer, but goes
through all code and tests with one rule for each kind of statement that the claim follows from what is believed of the operands. What is not covered by a rule becomes a type that is (without constants, or `Any`), and all that relied on it is tested again, until nothing changes. In the end every claim that is left
is one step from the others, which is a proof by induction over the run of the program: the first wrong value would come from a statement whose operands are right, and there the rule was tested. For the same reason, what a method returns can be assumed in a recursion, without a limit.

| | rule |
|:--|:--|
| constants, globals | exactly their value, if the binding is constant in this world |
| arguments | the types of the signature, which has to be exact (or, for native code, is what it is) |
| phi, upsilon, phic | each value that can come in is covered. A handler can be entered from each statement of its `try` |
| pi, and a value in a branch | only by the condition of the branch that dominates it: `isa` with a known type, `===`, `!==`, `not_int`, or a function that has a known result for each member of the union. A member is dropped only if the test is decided for all of it |
| builtins, intrinsic functions | a list, with a rule written by hand for each. All others are not believed. One with constants as operands is run, but one with floats only if each rounding mode, and flushing small numbers to zero, gives the same (`typecheck_one_result`): for arithmetic, if the exact result exists in the type: the compiler and the running program can have different modes |
| fields that are known better than their type | only those that cannot change: all of an immutable object, and `const` fields of a mutable one (`typecheck_pack`) |
| calls | the method is looked up. If the types are exact, there is one, and its body, tested itself for these types, returns no more than is claimed. Otherwise this holds for each method that can be meant. For `f(a, t...)`, where the number of elements of `t` is not known, this is each method for any number of them. If only one method can be meant, then the constants among the arguments count here too (`typecheck_wide`). A constant `Symbol` always counts. `diff_names`, which lowering calls for keywords, is worked out for two constants (`typecheck_diff`), and inference runs it then (`compares_names`) |
| rows, makers | nothing special: their code is tested like all other code, so also the result of a row comes from its code and not from inference. What the row says is tested by A3 and A4 |
| `ccall` | the declared type is believed (`Any` for `Ref{T}`; `Union{}` for a function that never returns) |
| type parameters | read from the instance, as the runtime does. Put into the signature of the method, within its bounds, this has to take the types of the call (`<:`, as the signature can say less than the call). A `TypeVar` means that it has no value |
| the exception | anything |

Then `typecheck_form` goes through the source as lowering made it, in step with the code, with a set of values that are the same for each variable. Each statement of the source has to have its counterpart with the same operands, in the same order. A branch may only be missing if its condition is confirmed as a constant,
and what follows a statement only if this is confirmed never to return. A jump without a line is one that the compiler inserted, as it puts blocks into another order: the code goes on where it leads (`typecheck_moved`). A variable that may be unassigned has to be tested. A statement in a `try` can always throw, so a handler may not be missing.

**Native code.** What runs is not the checked code but what the compiler makes of its own inference, for these types and maybe for wider ones (`account_larger`), and for the constants that it has propagated. `typecheck_native!` therefore runs inference with the parameters of the compiler, keeps each body that is inferred on the way
(`CompiledInterpreter`: for a callee in a recursion, or for constants, this can be other code than for the method alone), and tests all of it by the same rules, but strictly: here a claim that is not confirmed as it is gives a refusal, since the compiler uses it. There is one exception: the type of the exception may be too small, if it is only an operand of `isa`, whose result only chooses a branch, or thrown again: then the native code takes the other branch, and both are checked. No handler may be missing.
What inference takes for the type of a variable is a claim too, for each statement that reads it. It is not in the code with values instead of variables, but the methods that are called were inferred for it (`reads`, `typecheck_reads!`), unless its value is only given to other variables that nobody uses (`typecheck_idle`). What a variable is in a handler has to be the same value wherever in the `try`, or in one inside of it, the exception comes from (`typecheck_handlers`), see above. What the
code that is stored already says that it returns is compared too (`typecheck_stored`).

What remains for native code, and is **assumed**:

* The compiler gets the same results when it really compiles. A body in a recursion can depend on where inference began and on what was in the cache, and in the test all begins at the bodies of the program, with an empty cache. For code that is stored already only what it returns can be compared, as its statements are optimised.
* The compiler also runs functions to get a constant (`concrete_eval`), if it infers that they have no effects. The test only does this with methods of Julia, and refuses if the compiler could do it with another one and the result is not known (see "Where inference is not to be believed"). That the function gives the same value each time is an assumption about effects.
* Effects: the compiler deletes or moves a call that it takes for one without effects or errors. No rule here tests an effect. Methods of the program with promises are refused (A8, A12), and that a type parameter has no value is tested (`typecheck_defined!`), but not the rest of the inference of effects.
* The optimiser and the code generator, the functions of the runtime, `<:`, the method lookup, and that builtin and intrinsic functions do what the rules say.

Below a trusted method the claims are tested as well, but a call whose method is not known is allowed there, as far as A12 allows it.

How much did it find by itself, when it was written? 402 programs of the attackers were checked with other tests switched off (a selection is in `typecheck.jl` of the tests):

| switched off | accepted then without A13 | of these, refused by A13 | not refused |
|:--|:--|:--|:--|
| the tests in `infer_ir`, and that everything can throw in a `try` (there were no refused shapes then) | 55 that were not accepted before | 53 | 2: a type parameter without a value in a `try`, where the code has the test and the handler, so it is right |
| also `widened`, `growing_recursion` and all of A12 for native code | 129 | 81 | 48: 44 are accepted with all tests as well, the 2 above, and 2 for which inference has the right types |

What it costs: 8 of the 55 programs of this collection that were accepted without A13 are refused, see "Known refusals". Each program of stage 1 that was accepted still is.

### What `policy!` does

It can only push to `violations` and `lints`. `no_signature` is for a body of the user (not `is_julia_method`) without `own_meta`, that has a name of its own: not for closures, and not for methods that lowering makes for keywords and default arguments. `message(L, c, v)` is the text for the user.

## Known refusals

Programs that the plan expects in stage 1, and that are refused because a rule of the plan does not suffice. No special case was made for them.

* `s_zip`: `zip(v, w)` returns one object that refers to both arrays, and a call returns at most one region. So `v` and `w` get into one region, which is the violation `signature` for `@borrowck f(v, w)`. With `w=into(v)` in the signature the program is
  accepted.
* `s_some`: `pairs(v)` calls `axes` for a `OneTo{Int}`. Record 9 is only for arrays, as only these were audited, and a method with a row is not read for other types.

* A type that is not constant as an operand, see "Types as values": `x.t === Int` for a field `t::Type{Int}`, `T[]` for a type out of a container. With a field `t::DataType` the program can be accepted, if no method with a type parameter gets it.
* `f(@nospecialize(x::Integer)) = g(typeof(x))` and the like, see "Native code", even if `g` does not care about the type.
* A method that uses `T` and has an argument like `x::Tuple{Type{T},Int}`, or a tuple of types as a bound. With `x::Type{T}` or `x::Tuple{T,Int}` the program can be accepted.
* Each `try`, `@isdefined` or not, and the other shapes of "Shapes of code that are refused": `s_try`.
* A trusted method that prints something, or calls something that is only known when it runs.
* A field of a type like `(Tuple{Any,T} where T)`, if it is tested with `isa` against a type with a type variable that is there twice.
* After somebody defined more methods for `getproperty` than inference looks at (3 for a type that is not known), everything that uses `reinterpret(UInt, ::Int)`, which includes ranges with a step and indexing of matrices.

* `x::T...` with types or many elements, or a function as `@nospecialize` argument, whose type is used (`typeof(x)`): the native code is for a wider type, and there is no rule for a type that is made of a type that is not known exactly. Also `iterate(::Tuple)`, `zip(v, w...)` and recursion over such varargs.
* `llvmcall`, also below a trusted method, and `Expr(:throw_undef_if_not)` in the source.
* `sum(v)`, `maximum(v)`, `map(f, v)`: the compiler makes one code for all functions `f` and `op` that these methods hand on, and what this code calls is not known. Also `v[a:b]` and `[f(x) for x in v]`: one code for all types `T` in `similar(a, T, dims)`.
* `fill(x, n)` if `x` has a reference: the same reference is stored in each round of a loop, see "Shapes of code that are refused". `collect(a:b)` if `a` is not a constant.

## Tests

Each of these is run by itself: `joined.jl` (all parts together, and an error for each rule of the audit), `kernel.jl`, `signatures.jl`, `lowering.jl`, `verify.jl`, `account.jl` (with `account_parts.jl`), `typecheck.jl` (wrong types and wrong statements planted into all bodies of the small programs, with `--every` also into their native code, and old attacks without the other tests), `records.jl`, `stale.jl` (a changed program gets a new answer, and its old code is not used any more), `types.jl` (types as values, native code, what is compared at each check, and what was found late), `attacks.jl` (programs of attackers, each with one that is right), `fuzz_native.jl` (random programs, compiled and interpreted), `evidence.jl`, and

`julia test/borrowck/core/runcore.jl [T1] [T7] [T8] [solutions] [ledgers] [--upto=gate|solve] [--verbose]` needs no new build: `core.jl` evaluates the core as the module `Base.Compiler.BorrowCore` in the running Julia. `load_core("gate.jl" => "/my/gate.jl")` takes one file from somewhere else.

`julia test/borrowck/core/whole.jl [k/n]` is about `check_program`, with the core of the system image. After a change of the core it needs a new build.

Do the tests notice a mistake in the core? `mutants.sh` tries each change that `mutants.jl` lists for the files that are given (hours), and `row_mutants.jl` errors in the fields of the rows (a minute). `mutants_known.txt` has the changes that no test can notice, each with the
reason. After a change of the core, run it for the changed file. A survivor needs a test, or an entry there.

`T7`, `T8`, `joined.jl` and `evidence.jl` use the audited records. `--table=rows1` takes the test data instead, and `--table=PATH` another file of records (or `BORROWCK_CORE_TABLE` in the environment, which is how the processes that these tests start get it). The other tests are about
single parts of the core, and always use the test data. `evidence.jl rows` compares what each method does with its row, also with errors in the rows; `UNTESTED_ROWS` in `rows.jl` has the rows for which no error can be found in this way.

| author of | uses |
|:--|:--|
| the gate | `small_fn(stmts, types; argtypes)` and `authorize!` for one statement; `T1`; `TICKET_LEDGERS` has the tickets of small programs; `T7` and `T8` with `--upto=gate` |
| lowering and solver | `ticket_ledger(e)` is the input, `expected_solution(e)` what has to come out; `op_ledger(e)` is an input for `solve!` alone; `T8` with `--upto=solve` |
| `verify.jl` | `solutions`: a right and a wrong solution for each rule; `solved_ledger(e)` is a whole input |
| `account.jl` | `solved_ledger(e)`, where all operations have their statement |
| `typecheck.jl` | `run_check`, and the ledgers that it leaves |
| records | `rows1.jl` has the same methods as test data |

Solutions are written as text there. This is a notation for tests, that of `../borrowck_format.md` without its header, region 0, tokens and pointers:

```
fn f checked            name and status, for trusted functions also a reason
region 1 mut            the mode of each region with a parameter
var 1 1                 a variable and its region
params _ 1              variables, or _ for 0
ret 1                   none, new, or a region
block 1 handler 2
in 1                    `usable`
call 2 g _ 1 @7.1       an operation of statement 7, case 1
ret 2 @8                or `goto B...`, or `throw`
end
```

An example, `b.v = v` in a method with `@own b=:mut v=into(b) keep(b::Box, v::Vector{Int})`. The body of `keep` has 10 statements, and statement 5 is `Base.setproperty!(_2, :v, _3)`. Its tickets are

```julia
Ticket(1, T_FORM)                                     # the function `_borrowck_guard`
Ticket(2, 1, T_ROW, 20, FnKey(guard))                 # its call
Ticket(3, T_FORM), Ticket(4, T_FORM)                  # goto #4 if not %2; nothing
Ticket(5, 1, T_BODY, 0, FnKey(setproperty, ((3, :v),)))
Ticket(6, T_FORM), Ticket(7, T_FORM)                  # nothing; return
Ticket(8, T_FORM), Ticket(9, 1, T_ROW, 21, FnKey(unchecked)), Ticket(10, T_FORM)
```

and the operation of statement 5 is `Op(OP_CALL, 5, 1, 3, [0, 1, 0, 2], 2)`: function 2, with the variables 1 (`b`) and 2 (`v`), and the result 3. All three are in one region, `group == [0, 2, 2]`, `mode == [MODE_VALUE, MODE_M, MODE_M]`, `ret == RET_NONE`. The body of `setproperty!` ends with
`Op(OP_STORE, 9, 0, 0, [1, 2], 0)`, `Op(OP_COPY, 9, 0, 3, [2], 0)`. `corpus/ledgers.jl` has all of it.
