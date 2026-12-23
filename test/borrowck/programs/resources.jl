# entry: main(100)
# bench: main(20000)
# result: (100, 5050, 0)
# about: Objects that own something outside of Julia, with a finalizer: a pool of numbered handles, and a text buffer in
#        memory of the C library behind a small trusted interface.

const OPEN = Threads.Atomic{Int}(0)
const CLOSED = Threads.Atomic{Int}(0)

mutable struct Handle
    id::Int
end
function release_handle(h::Handle)
    if h.id != 0
        h.id = 0
        Threads.atomic_sub!(OPEN, 1)
        Threads.atomic_add!(CLOSED, 1)
    end
    return nothing
end
@borrowck function open_handle(id::Int)
    h = Handle(id)
    Threads.atomic_add!(OPEN, 1)
    finalizer(release_handle, h)
    return h
end
@borrowck @noinline identify(h::Handle) = h.id == 0 ? error("the handle is closed") : h.id

mutable struct Connection
    const handle::Handle
    const received::Vector{UInt8}
end
@borrowck Connection(id::Int) = Connection(open_handle(id), zeros(UInt8, 4096))
@own c=:mut function receive!(c::Connection)
    id = identify(c.handle)
    for i in eachindex(c.received)
        c.received[i] = UInt8((i + id) % 256)
    end
    return length(c.received)
end

@borrowck function session(id::Int)
    c = Connection(id)
    n = receive!(c)
    n == 4096 || error("incomplete")
    return identify(c.handle)
end

# Text in memory from `malloc`. Only these functions can create or change a `TextBuffer`, because it has a pointer.
mutable struct TextBuffer
    ptr::Ptr{UInt8}
    len::Int
    capacity::Int
end
@own trusted=:allocates function open_text(capacity::Int)
    capacity = clamp(capacity, 16, 2^40)
    p = Ptr{UInt8}(Libc.malloc(capacity))
    p == C_NULL && throw(OutOfMemoryError())
    return TextBuffer(p, 0, capacity)
end
@own trusted=:checks_the_capacity b=:mut function append_text!(b::TextBuffer, s::String)
    n = sizeof(s)
    if b.len + n > b.capacity
        p = Ptr{UInt8}(Libc.realloc(b.ptr, 2 * (b.len + n)))
        p == C_NULL && throw(OutOfMemoryError())
        b.ptr = p
        b.capacity = 2 * (b.len + n)
    end
    GC.@preserve s unsafe_copyto!(b.ptr + b.len, pointer(s), n)
    b.len += n
    return nothing
end
@own trusted=:copies_the_text text(b::TextBuffer) = unsafe_string(b.ptr, b.len)
@own trusted=:frees_what_the_caller_gives_away b=:move close_text!(b::TextBuffer) = Libc.free(b.ptr)

@borrowck function transcript(n::Int)
    b = open_text(16)
    for i in 1:n
        append_text!(b, string("message ", i, "\n"))
    end
    s = text(b)
    close_text!(b)
    return count(==('\n'), s)
end

@borrowck function main(n::Int)
    total = 0
    before = CLOSED[]
    for id in 1:n
        total += session(id)
    end
    closed = CLOSED[] - before
    closed <= n || error("closed twice")
    return (transcript(n), total, OPEN[] < 0 ? 1 : 0)
end

#= mutant double_free
rule: use_after_move
at: close_text!(b); close_text!(b)
demo: (for _ in 1:1000; transcript(1); end; false)
why: The memory is freed twice.

-    close_text!(b)
+    close_text!(b); close_text!(b)
=#

#= mutant use_after_free
rule: use_after_move
at: s = text(b)
demo: any(_ -> (try transcript(200) != 200 catch; true end), 1:200)
why: The text is read after its memory was freed.

-    s = text(b)
-    close_text!(b)
+    close_text!(b)
+    s = text(b)
=#

#= mutant forged_buffer
rule: unsupported
at: TextBuffer(b.ptr
demo: (for _ in 1:1000; transcript(1); end; false)
why: Only trusted code may create an object with a pointer, since the trusted functions rely on it.

-    s = text(b)
+    s = text(b)
+    close_text!(TextBuffer(b.ptr, 0, 16))
=#

#= mutant finalizer_uses_child
rule: finalizer
at: c.received
why: The finalizer of the array, or of what it belongs to, may have run already.

-@borrowck Connection(id::Int) = Connection(open_handle(id), zeros(UInt8, 4096))
+clear(c::Connection) = (c.received[1] = 0; nothing)
+@borrowck function Connection(id::Int)
+    c = Connection(open_handle(id), zeros(UInt8, 4096))
+    finalizer(clear, c)
+    return c
+end
=#
