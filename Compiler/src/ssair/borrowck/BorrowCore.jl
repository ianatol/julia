# The new core of the borrow checker. Not part of the build yet: test/borrowck/core/core.jl loads it into `Base.Compiler`.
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

include("interface.jl")
include("tables.jl")
include("kinds.jl")
include("gate.jl")
include("lower.jl")
include("solve.jl")
include("verify.jl")
include("policy.jl")
include("typecheck.jl")
include("account.jl")
include("records.jl")

end # baremodule BorrowCore
