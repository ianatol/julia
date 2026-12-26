# What the compiler will have to do with the evidence of a verdict, as long as the core is not a part of it: a `CodeInstance` with an edge for each `Lookup` and each
# `BindingUse` in the evidence of the ledger, and nothing else. Julia itself then says whether these edges suffice: after a change that matters, the code must not be valid.

module Stale
using ..BorrowCoreTest: BorrowCoreTest, CORE, run_check, exact_call
const C = Base.Compiler

# The edges of the compiler, see `ForwardToBackedgeIterator` in Compiler/src/typeinfer.jl
function edges_of(L)
    BC = CORE[]
    edges = Any[]
    for e in L.evidence
        if e isa BC.BindingUse
            push!(edges, convert(Core.Binding, e.ref))
        elseif e.method === nothing
            push!(edges, e.sig, Core.methodtable)
        else
            for match in C._methods_by_ftype(e.sig, nothing, -1, L.world)
                match.method === e.method && push!(edges, C.specialize_method(match))
            end
        end
    end
    return Core.svec(edges...)
end

function code(mi, edges)
    ci = Core.CodeInstance(mi, :borrowck_test, Any, Any, nothing, nothing, Int32(0), Base.get_world_counter(), typemax(UInt), UInt32(0), nothing, nothing, edges)
    ccall(:jl_mi_cache_insert, Cvoid, (Any, Any), mi, ci)
    C.store_backedges(ci, edges)
    return ci
end
valid(ci) = ci.max_world == typemax(UInt)

# The code of `mi` and of a caller, which knows nothing but that it calls `mi`
function codes(mi, L)
    m = only(methods(Core.eval(Module(), :(caller() = 1))))
    return code(mi, edges_of(L)), code(C.specialize_method(m, Tuple{typeof(m.sig.parameters[1].instance)}, Core.svec()), Core.svec(mi))
end
end
