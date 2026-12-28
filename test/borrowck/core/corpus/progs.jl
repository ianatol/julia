# The small programs of the plan. (It counts 72; the list has 69, and two helper functions.) Those of stage 1 are the 42 whose calls are covered by the rows and makers of stage 1 (measured).
# Stage 2 and 3 are expectations: they follow the lists of candidates in the plan.
#
# They have signatures, as a method of the user without one is a violation. Modes of arguments follow from what the body does.

const PROGS = Case[
    Case("s_index", :accepted, 1, "s_index, (Vector{Float64},)", Symbol[], "", raw"""
        @borrowck s_index(v::Vector{Float64})=(s=0.0; for i in 1:length(v); s+=v[i]; end; s)
        """),
    Case("s_iter", :accepted, 1, "s_iter, (Vector{Float64},)", Symbol[], "", raw"""
        @borrowck s_iter(v::Vector{Float64})=(s=0.0; for x in v; s+=x; end; s)
        """),
    Case("s_each", :accepted, 1, "s_each, (Vector{Int},)", Symbol[], "", raw"""
        @own v=:mut ret=:v s_each(v::Vector{Int})=(for i in eachindex(v); v[i]=2v[i]+1; end; v)
        """),
    Case("s_while", :accepted, 1, "s_while, (Int,)", Symbol[], "", raw"""
        @borrowck s_while(n::Int)=(i=0;s=0; while i<n; i+=1; s+=i; end; s)
        """),
    Case("s_step", :accepted, 1, "s_step, (Int,)", Symbol[], "", raw"""
        @borrowck s_step(n::Int)=(s=0; for i in n:-1:1; s+=i; end; s)
        """),
    Case("s_step2", :accepted, 1, "s_step2, (Int,)", Symbol[], "", raw"""
        @borrowck s_step2(n::Int)=(s=0; for i in 1:2:n; s+=i; end; s)
        """),
    Case("s_struct", :accepted, 1, "s_struct, (P,P)", Symbol[], "", raw"""
        struct P; x::Float64; y::Float64; end
        @borrowck s_struct(p::P,q::P)=P(p.x+q.x,p.y*q.y)
        """),
    Case("s_mut", :accepted, 1, "s_mut, (Acc,Float64)", Symbol[], "", raw"""
        mutable struct Acc; n::Int; v::Vector{Float64}; end
        @own a=:mut s_mut(a::Acc,x::Float64)=(a.n+=1; a.v[1]=x; a.n)
        """),
    Case("s_list", :accepted, 1, "s_list, (Node,)", Symbol[], "", raw"""
        mutable struct Node; val::Int; next::Union{Node,Nothing}; end
        @borrowck s_list(n::Node)=(k=0; c=n; while c!==nothing; k+=c.val; c=c.next; end; k)
        """),
    Case("s_mk", :accepted, 1, "s_mk, (Int,)", Symbol[], "", raw"""
        mutable struct Node; val::Int; next::Union{Node,Nothing}; end
        @borrowck s_mk(n::Int)=(h=Node(1,nothing); for i in 1:n; h=Node(i,h); end; h)
        """),
    Case("s_fib", :accepted, 1, "s_fib, (Int,)", Symbol[], "", raw"""
        @borrowck s_fib(n::Int)= n<2 ? n : s_fib(n-1)+s_fib(n-2)
        """),
    Case("s_clos", :accepted, 1, "s_clos, (Vector{Float64},Float64)", Symbol[], "", raw"""
        @borrowck s_clos(v::Vector{Float64},k::Float64)=(f=x->x*k; s=0.0; for i in 1:length(v); s+=f(v[i]); end; s)
        """),
    Case("s_callhof", :accepted, 1, "s_callhof, (Vector{Float64},)", Symbol[], "", raw"""
        @borrowck s_hof(f,v)=(s=0.0; for i in 1:length(v); s+=f(v[i]); end; s)
        @borrowck s_callhof(v::Vector{Float64})=s_hof(x->x+1,v)
        """),
    Case("s_tuple", :accepted, 1, "s_tuple, (Tuple{Int,Float64},)", Symbol[], "", raw"""
        @borrowck s_tuple(t::Tuple{Int,Float64})=begin; (a,b)=t; a+b; end
        """),
    Case("s_ntup", :accepted, 1, "s_ntup, (NTuple{3,Int},Int)", Symbol[], "", raw"""
        @borrowck s_ntup(t::NTuple{3,Int},i::Int)=t[i]
        """),
    Case("s_matrix", :accepted, 1, "s_matrix, (Matrix{Float64},)", Symbol[], "", raw"""
        @borrowck s_matrix(a::Matrix{Float64})=(s=0.0; for j in 1:size(a,2), i in 1:size(a,1); s+=a[i,j]; end; s)
        """),
    Case("s_intdiv", :accepted, 1, "s_intdiv, (Int,Int)", Symbol[], "", raw"""
        @borrowck s_intdiv(a::Int,b::Int)=div(a,b)+rem(a,b)+mod(a,b)
        """),
    Case("s_float", :accepted, 3, "s_float, (Float64,)", Symbol[], "", raw"""
        @borrowck s_float(x::Float64)=sqrt(abs(x))+floor(x)-min(x,2.0)*max(x,1.0)/3
        """),
    Case("s_conv", :accepted, 1, "s_conv, (Int,Float64)", Symbol[], "", raw"""
        @borrowck s_conv(n::Int,x::Float64)=Float64(n)*x+n
        """),
    Case("s_round", :accepted, 1, "s_round, (Float64,)", Symbol[], "", raw"""
        @borrowck s_round(x::Float64)=round(Int,x)+trunc(Int,x)
        """),
    Case("s_cmp", :accepted, 1, "s_cmp, (Int,Float64)", Symbol[], "", raw"""
        @borrowck s_cmp(a::Int,b::Float64)=(a<b)+(a==b)
        """),
    Case("s_int32", :accepted, 1, "s_int32, (Int32,Int)", Symbol[], "", raw"""
        @borrowck s_int32(a::Int32,b::Int)=a+b
        """),
    Case("s_try", :accepted, 1, "s_try, (Vector{Int},Int)", Symbol[], "", raw"""
        @borrowck function s_try(v::Vector{Int},i::Int); try; return v[i]; catch; return 0; end; end
        """),
    Case("s_throw", :accepted, 1, "s_throw, (Int,)", Symbol[], "", raw"""
        @borrowck s_throw(n::Int)= n<0 ? throw(ArgumentError("neg")) : n
        """),
    Case("s_error", :accepted, 1, "s_error, (Int,)", Symbol[], "", raw"""
        @borrowck s_error(n::Int)= n<0 ? error("neg") : n
        """),
    Case("s_undef", :accepted, 1, "s_undef, (Int,)", Symbol[], "", raw"""
        @borrowck s_undef(n::Int)=(v=Vector{Float64}(undef,n); for i in 1:n; v[i]=i; end; v)
        """),
    Case("s_ref", :accepted, 1, "s_ref, (Int,)", Symbol[], "", raw"""
        @borrowck s_ref(n::Int)=(r=Ref(0); for i in 1:n; r[]+=i; end; r[])
        """),
    Case("s_first", :accepted, 1, "s_first, (Vector{Int},)", Symbol[], "", raw"""
        @borrowck s_first(v::Vector{Int})=isempty(v) ? 0 : first(v)+last(v)+v[end]
        """),
    Case("s_enum", :accepted, 1, "s_enum, (Vector{Int},)", Symbol[], "", raw"""
        @borrowck s_enum(v::Vector{Int})=(s=0; for (i,x) in enumerate(v); s+=i*x; end; s)
        """),
    Case("s_zip", :accepted, 1, "s_zip, (Vector{Int},Vector{Int})", Symbol[], "", raw"""
        @borrowck s_zip(v::Vector{Int},w::Vector{Int})=(s=0; for (a,b) in zip(v,w); s+=a*b; end; s)
        """),
    Case("s_nested", :accepted, 1, "s_nested, (Vector{Vector{Int}},)", Symbol[], "", raw"""
        @borrowck s_nested(v::Vector{Vector{Int}})=(s=0; for w in v; for x in w; s+=x; end; end; s)
        """),
    Case("s_complex", :accepted, 1, "s_complex, (ComplexF64,ComplexF64)", Symbol[], "", raw"""
        @borrowck s_complex(a::ComplexF64,b::ComplexF64)=a*b+a
        """),
    Case("s_pow", :accepted, 2, "s_pow, (Float64,Int)", Symbol[], "", raw"""
        @borrowck s_pow(x::Float64,n::Int)=x^2+x^n
        """),
    Case("s_ipow", :accepted, 2, "s_ipow, (Int,Int)", Symbol[], "", raw"""
        @borrowck s_ipow(x::Int,n::Int)=x^n
        """),
    Case("s_char", :accepted, 1, "s_char, (Char,)", Symbol[], "", raw"""
        @borrowck s_char(c::Char)=c=='a' || ('0'<=c<='9')
        """),
    Case("s_bits", :accepted, 2, "s_bits, (Int,)", Symbol[], "", raw"""
        @borrowck s_bits(n::Int)=(n>>2)⊻(n<<3)&count_ones(n)
        """),
    Case("s_pair", :accepted, 1, "s_pair, (Int,)", Symbol[], "", raw"""
        @borrowck s_pair(n::Int)=(p=n=>2; p.first+p.second)
        """),
    Case("s_named", :accepted, 1, "s_named, (Int,)", Symbol[], "", raw"""
        @borrowck s_named(n::Int)=(t=(a=n,b=2.0); t.a+t.b)
        """),
    Case("s_some", :accepted, 1, "s_some, (Vector{Int},)", Symbol[], "", raw"""
        @borrowck s_some(v::Vector{Int})=(for (i,x) in pairs(v); x==3&&return i; end; nothing)
        """),
    Case("s_kwcall", :accepted, 2, "s_kwcall, (Int,)", Symbol[], "", raw"""
        @borrowck s_kw(n::Int;k::Int=2)=n*k
        @borrowck s_kwcall(n::Int)=s_kw(n;k=3)
        """),
    Case("s_lit", :accepted, 1, "s_lit, ()", Symbol[], "", raw"""
        @borrowck s_lit()=[1,2,3]
        """),
    Case("s_zeros", :accepted, 1, "s_zeros, (Int,)", Symbol[], "", raw"""
        @borrowck s_zeros(n::Int)=zeros(n)
        """),
    Case("s_zeros2", :accepted, 1, "s_zeros2, (Int,)", Symbol[], "", raw"""
        @borrowck s_zeros2(n::Int)=zeros(Int,n,n)
        """),
    Case("s_fill", :accepted, 1, "s_fill, (Int,)", Symbol[], "", raw"""
        @borrowck s_fill(n::Int)=fill(1.0,n)
        """),
    Case("s_push", :accepted, 2, "s_push, (Int,)", Symbol[], "", raw"""
        @borrowck s_push(n::Int)=(v=Int[]; for i in 1:n; push!(v,i); end; v)
        """),
    Case("s_pop", :accepted, 2, "s_pop, (Vector{Int},)", Symbol[], "", raw"""
        @own v=:mut s_pop(v::Vector{Int})=pop!(v)
        """),
    Case("s_copy", :accepted, 2, "s_copy, (Vector{Int},)", Symbol[], "", raw"""
        @borrowck s_copy(v::Vector{Int})=copy(v)
        """),
    Case("s_sum", :accepted, 2, "s_sum, (Vector{Float64},)", Symbol[], "", raw"""
        @borrowck s_sum(v::Vector{Float64})=sum(v)
        """),
    Case("s_max", :accepted, 2, "s_max, (Vector{Float64},)", Symbol[], "", raw"""
        @borrowck s_max(v::Vector{Float64})=maximum(v)
        """),
    Case("s_append", :accepted, 2, "s_append, (Vector{Int},Vector{Int})", Symbol[], "", raw"""
        @own v=:mut ret=:v s_append(v::Vector{Int},w::Vector{Int})=append!(v,w)
        """),
    Case("s_resize", :accepted, 2, "s_resize, (Vector{Int},)", Symbol[], "", raw"""
        @own v=:mut ret=:v s_resize(v::Vector{Int})=(resize!(v,3);empty!(v))
        """),
    Case("s_slice", :accepted, 3, "s_slice, (Vector{Int},)", Symbol[], "", raw"""
        @borrowck s_slice(v::Vector{Int})=v[2:3]
        """),
    Case("s_copyto", :accepted, 2, "s_copyto, (Vector{Int},Vector{Int})", Symbol[], "", raw"""
        @own v=:mut ret=:v s_copyto(v::Vector{Int},w::Vector{Int})=copyto!(v,w)
        """),
    Case("s_fill!", :accepted, 1, "s_fill!, (Vector{Float64},)", Symbol[], "", raw"""
        @own v=:mut ret=:v s_fill!(v::Vector{Float64})=fill!(v,0.0)
        """),
    Case("s_eqv", :accepted, 2, "s_eqv, (Vector{Int},Vector{Int})", Symbol[], "", raw"""
        @borrowck s_eqv(v::Vector{Int},w::Vector{Int})=v==w
        """),
    Case("s_comp", :accepted, 3, "s_comp, (Int,)", Symbol[], "", raw"""
        @borrowck s_comp(n::Int)=[i*i for i in 1:n]
        """),
    Case("s_view", :accepted, 3, "s_view, (Vector{Int},)", Symbol[], "", raw"""
        @borrowck s_view(v::Vector{Int})=(w=view(v,2:3); w[1])
        """),
    Case("s_dget", :accepted, 2, "s_dget, (Dict{Int,Int},Int)", Symbol[], "", raw"""
        @borrowck s_dget(d::Dict{Int,Int},k::Int)=get(d,k,0)
        """),
    Case("s_dset", :accepted, 2, "s_dset, (Dict{Int,Int},Int)", Symbol[], "", raw"""
        @own d=:mut ret=:d s_dset(d::Dict{Int,Int},k::Int)=(d[k]=1;d)
        """),
    Case("s_dnew", :accepted, 2, "s_dnew, ()", Symbol[], "", raw"""
        @borrowck s_dnew()=Dict{Int,Int}()
        """),
    Case("s_diter", :accepted, 3, "s_diter, (Dict{Int,Int},)", Symbol[], "", raw"""
        @borrowck s_diter(d::Dict{Int,Int})=(s=0; for (k,v) in d; s+=k*v; end; s)
        """),
    Case("s_dstr", :accepted, 2, "s_dstr, (Dict{String,Int},String)", Symbol[], "", raw"""
        @borrowck s_dstr(d::Dict{String,Int},k::String)=haskey(d,k)
        """),
    Case("s_strit", :accepted, 2, "s_strit, (String,)", Symbol[], "", raw"""
        @borrowck s_strit(s::String)=(n=0; for c in s; n+= c=='a'; end; n)
        """),
    Case("s_strcat", :accepted, 3, "s_strcat, (String,String)", Symbol[], "", raw"""
        @borrowck s_strcat(a::String,b::String)=a*b
        """),
    Case("s_streq", :accepted, 1, "s_streq, (String,String)", Symbol[], "", raw"""
        @borrowck s_streq(a::String,b::String)=a==b
        """),
    Case("s_strlen", :accepted, 2, "s_strlen, (String,)", Symbol[], "", raw"""
        @borrowck s_strlen(a::String)=length(a)
        """),
    Case("s_sort", :accepted, 3, "s_sort, (Vector{Int},)", Symbol[], "", raw"""
        @own v=:mut ret=:v s_sort(v::Vector{Int})=sort!(v)
        """),
    Case("s_map", :accepted, 3, "s_map, (Vector{Int},)", Symbol[], "", raw"""
        @borrowck s_map(v::Vector{Int})=map(x->x+1,v)
        """),
    Case("s_foreach", :accepted, 1, "s_foreach, (Vector{Int},)", Symbol[], "", raw"""
        @borrowck s_foreach(v::Vector{Int})=(foreach(x->x,v);1)
        """),

    # Safe programs that a design refused without need (O1 to O5 of the attack)
    Case("O1", :accepted, 1, "f, (Union{Nothing,Int},)", Symbol[], "`!==` is a form, like `===`", raw"""
        @borrowck f(x::Union{Nothing,Int}) = x !== nothing ? x : 0
        """),
    Case("O2", :accepted, 1, "f, (Int,)", Symbol[], "bodies of Base without a row are read", raw"""
        @borrowck f(n::Int) = (v = zeros(Int, n); s = isempty(v) ? 0 : first(v); s == n ? 1 : s)
        """),
    Case("O3", :accepted, 1, "f, (Int,)", Symbol[], "a constant of a plain struct of the user is a literal", raw"""
        struct Point; x::Int; y::Int; end
        const ORIGIN = Point(0, 0)
        @borrowck f(n::Int) = n + ORIGIN.x + ORIGIN.y
        """),
    Case("O4", :accepted, 2, "f, (Vector{Vector{Int}},)", Symbol[], "a loop in user code. `foreach(x -> push!(x, 1), xs)` is the same after `foreach` was read", raw"""
        @own xs=:mut f(xs::Vector{Vector{Int}}) = (for x in xs; push!(x, 1); end; nothing)
        """),
    Case("O4b", :accepted, 1, "f, (Vector{Vector{Int}},)", Symbol[], "the same as O4 without growing", raw"""
        @own xs=:mut f(xs::Vector{Vector{Int}}) = (foreach(x -> (x[1] = 1; nothing), xs); nothing)
        """),
    Case("O5", :accepted, 1, "f, (Int,)", Symbol[], "`foreach` and `enumerate` on a closure of the user. Closures that Base itself makes need a maker, and none is needed in stage 1", raw"""
        @borrowck f(n::Int) = (s = Ref(0); v = fill(n, 3); foreach(x -> (s[] += x; nothing), v); s[])
        """),

    # Signatures, by section 6 of the plan
    Case("sig_ret", :accepted, 1, "f, (Vector{Int},)", Symbol[], "`ret` names the argument", raw"""
        @own v=:borrow ret=:v f(v::Vector{Int}) = v
        """),
    Case("sig_into", :accepted, 1, "f, (Int,)", Symbol[], "stores one argument in another", raw"""
        mutable struct Box; v::Vector{Int}; end
        @own b=:mut v=into(b) put!_(b::Box, v::Vector{Int}) = (b.v = v; nothing)
        @borrowck f(n::Int) = (b = Box([1]); put!_(b, [n]); b.v[1])
        """),
    Case("sig_functor", :accepted, 1, "f, (Int,)", Symbol[], "`self` is the called object", raw"""
        mutable struct Adder; n::Int; end
        @own self=:mut (a::Adder)(x::Int) = (a.n += x; a.n)
        @borrowck f(n::Int) = (a = Adder(1); a(n) + a(n))
        """),
    Case("sig_kw", :accepted, 2, "f, (Int,)", Symbol[], "a method with keywords", raw"""
        @own v=:mut add!(v::Vector{Int}; by::Int=1) = (v[1] += by; nothing)
        @borrowck f(n::Int) = (v = [n]; add!(v; by=2); v[1])
        """),
    Case("sig_argument_self", :accepted, 1, "f, (Int,)", Symbol[], "an argument with the name `self` is just an argument", raw"""
        mutable struct Store; n::Int; end
        @own self=:mut keep!(self::Store, n::Int) = (self.n = n; nothing)
        @borrowck f(n::Int) = (s = Store(0); keep!(s, n); s.n)
        """),
    Case("move", :accepted, 1, "f, (Int,)", Symbol[], "", raw"""
        @borrowck f(n::Int) = (v = [n]; w = move(v); w[1])
        """),
    Case("drop", :accepted, 1, "f, (Int,)", Symbol[], "", raw"""
        @borrowck f(n::Int) = (v = [n]; x = v[1]; drop!(v); x)
        """),

    # One small program for each rule of stage 1
    Case("no_signature", :rejected, 1, "f, (Int,)", [:no_signature], "", raw"""
        g(n::Int) = n + 1
        @borrowck f(n::Int) = g(n)
        """),
    Case("read_only", :rejected, 1, "f, (Vector{Int},)", [:read_only], "", raw"""
        @borrowck f(v::Vector{Int}) = (v[1] = 1; nothing)
        """),
    Case("use_after_move", :rejected, 1, "f, (Int,)", [:use_after_move], "", raw"""
        @borrowck f(n::Int) = (v = [n]; w = move(v); v[1] + w[1])
        """),
    Case("use_after_drop", :rejected, 1, "f, (Int,)", [:use_after_move], "", raw"""
        @borrowck f(n::Int) = (v = [n]; drop!(v); v[1])
        """),
    Case("not_owned", :rejected, 1, "f, (Vector{Int},)", [:not_owned], "", raw"""
        @borrowck f(v::Vector{Int}) = (drop!(v); nothing)
        """),
    Case("aliased_arguments", :rejected, 1, "f, (Int,)", [:aliased_arguments], "", raw"""
        @own a=:mut b=:borrow g(a::Vector{Int}, b::Vector{Int}) = (a[1] = b[1]; nothing)
        @borrowck f(n::Int) = (v = [n]; g(v, v); v[1])
        """),
    Case("shared_state", :rejected, 1, "f, (Int,)", [:shared_state], "", raw"""
        const SEEN = [0]
        @borrowck f(n::Int) = (SEEN[1] = n; nothing)
        """),
    Case("signature_ret", :rejected, 1, "f, (Vector{Int},)", [:signature], "the result is not fresh", raw"""
        @borrowck f(v::Vector{Int}) = v
        """),
    Case("signature_store", :rejected, 1, "f, (Vector{Vector{Int}}, Vector{Int})", [:signature], "links two arguments", raw"""
        @own a=:mut v=:borrow f(a::Vector{Vector{Int}}, v::Vector{Int}) = (a[1] = v; nothing)
        """),
    Case("signature_name", :rejected, 1, "f, (Vector{Int},)", [:signature], "the name is not that of an argument", raw"""
        @own w=:mut f(v::Vector{Int}) = v[1]
        """),
    Case("bounds", :rejected, 1, "f, (Vector{Int}, Int)", [:bounds], "", raw"""
        @borrowck f(v::Vector{Int}, i::Int) = @inbounds v[i]
        """),
]

# Not accepted, although the plan counts them for stage 1: the phrase of the refusal, and the cause. See interface.md, "Known refusals"
const KNOWN_REFUSALS = Dict(
    "s_try" => (:native, "it has a `try`, and the compiler can be wrong about what happens after an exception"),
    "s_zip" => (:signature, "`zip(v, w)` puts both arrays into one object that is the result of a call, so `v` and `w` are linked"))
# The same for the audited records only. With the test data of rows1.jl these programs are accepted
const AUDIT_REFUSALS = Dict(
    "s_some" => (:types, "`pairs(v)` calls `axes` for a `OneTo{Int}`, and record 9 is only for arrays, as nobody has audited more"))
known_refusals() = table_name() == "rows1" ? KNOWN_REFUSALS : merge(KNOWN_REFUSALS, AUDIT_REFUSALS)
