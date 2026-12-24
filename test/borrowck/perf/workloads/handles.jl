const ABOUT = "short-lived objects that own memory of the C library, with a finalizer that frees it"
const EXPECT = "gain in memory: the collector does not know how large they are"
const SIZES = [:medium => ((3,), (50_000,))]

mutable struct Image
    ptr::Ptr{Float32}
    const n::Int
end
@own trusted=:the_finalizer_of_an_image free_image(i::Image) = (p = i.ptr; i.ptr = C_NULL; Libc.free(p); nothing)

@own trusted=:allocates function raw_image(n::Int)
    0 < n < 2^30 || throw(ArgumentError("size"))
    p = Ptr{Float32}(Libc.malloc(4n))
    p == C_NULL && throw(OutOfMemoryError())
    return Image(p, n)
end
@own trusted=:writes_within_the_image i=:mut function paint!(i::Image, c::Float32)
    p = i.ptr
    p == C_NULL && error("closed")
    GC.@preserve i for k in 1:i.n
        unsafe_store!(p, c + Float32(k % 16), k)
    end
    return nothing
end
@own trusted=:reads_within_the_image function brightness(i::Image)
    p = i.ptr
    p == C_NULL && error("closed")
    s = 0f0
    GC.@preserve i for k in 1:i.n
        s += unsafe_load(p, k)
    end
    return s
end

@borrowck function open_image(n::Int)
    i = raw_image(n)
    finalizer(free_image, i)
    return i
end

@borrowck function run(count::Int)
    total = 0.0
    for c in 1:count
        i = open_image(20_000)
        paint!(i, Float32(c % 7))
        total += brightness(i)
    end
    return total
end

function released(count) # `finalize` at the death point, which is what a hint does
    total = 0.0
    for c in 1:count
        i = open_image(20_000)
        paint!(i, Float32(c % 7))
        total += brightness(i)
        finalize(i)
    end
    return total
end
function inplace(count)
    total = 0.0
    i = open_image(20_000)
    for c in 1:count
        paint!(i, Float32(c % 7))
        total += brightness(i)
    end
    finalize(i)
    return total
end
