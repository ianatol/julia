# The kernel: decides which statements are allowed. (Package P2 replaces this file. Until then, everything is refused.)

mutable struct Kernel
    const world::UInt
    const table::RowTable
    const interp::KernelInterpreter
    ledger::Union{Nothing,Ledger}   # `nothing` until `check` starts, or if a single statement is tested
end
Kernel(world::UInt, table::RowTable=RowTable()) = Kernel(world, table, KernelInterpreter(world), nothing)

# `nothing`, or why the body of this method cannot be read
readable(m::Method) = refusal(0, :internal, "the kernel is not written yet")

function kernel_ir(K::Kernel, key::FnKey)
    ir = infer_ir(K.interp, key)
    return ir === nothing ? refusal(0, :inference) : ir
end

authorize!(K::Kernel, fn::KFn, idx::Int) = refusal(idx, :internal, "the kernel is not written yet")

function check(world::UInt, mi::MethodInstance, table::RowTable=ROW_TABLE[])
    K = Kernel(world, table)
    key = FnKey(mi)
    L = K.ledger = Ledger(world, key, table)
    ir = kernel_ir(K, key)
    fn = add_fn!(L, key, ir isa IRCode ? ir : nothing)
    if ir isa Refusal
        push!(fn.refusals, ir)
        return L
    end
    for idx = 1:length(ir.stmts)
        r = authorize!(K, fn, idx)
        if r isa Refusal
            push!(fn.refusals, r)
        else
            append!(fn.tickets, r)
        end
    end
    return L
end
