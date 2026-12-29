# The second checker behind `Base.check_program`, which has to accept each program as well. base/sysimg.jl loads it into `Base.Compiler` when Base is complete, and
# test/borrowck/core/core.jl loads it again, for tests of changes.
# interface.jl defines all types that the files share, and interface.md says what each file has to do.
baremodule BorrowCore

using Base
using ..Compiler: Compiler

function include(x::String)
    if !Base.isdefined(Base, :end_base_include)
        # During bootstrap, all includes are relative to `base/`
        x = ccall(:jl_prepend_string, Base.Ref{String}, (Any, Any), "ssair/borrowck/", x)
    end
    Compiler.include(@__MODULE__, x)
end

include("../borrowck_disjoint.jl")
include("interface.jl")
include("tables.jl")
include("kinds.jl")
include("gate.jl")
include("lower.jl")
include("solve.jl")
include("verify.jl")
include("policy.jl")
include("stores.jl")
include("typecheck.jl")
include("account.jl")
include("records.jl")
include("verdict.jl")

end # baremodule BorrowCore
