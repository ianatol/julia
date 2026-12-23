# entry: main(200)
# bench: main(200000)
# result: (200, 20100, 19900)
# about: A ring buffer and a stack in memory from `malloc`, and message framing through raw pointers.

using Base: Owned, checked_pointer

mutable struct Ring
    const data::Owned{Int}
    head::Int
    count::Int
end
@borrowck Ring(n::Int) = Ring(Owned{Int}(n), 0, 0)

@own r=:mut function put_back!(r::Ring, x::Int)
    n = length(r.data)
    r.count == n && throw(ArgumentError("the ring is full"))
    r.data[mod(r.head + r.count, n) + 1] = x
    r.count += 1
    return nothing
end
@own r=:mut function take_front!(r::Ring)
    r.count == 0 && throw(ArgumentError("the ring is empty"))
    x = r.data[r.head + 1]
    r.head = mod(r.head + 1, length(r.data))
    r.count -= 1
    return x
end

# A frame has a header of 8 bytes: length and checksum
@borrowck function encode(payload::Vector{UInt8})
    frame = Vector{UInt8}(undef, 8 + length(payload))
    copyto!(frame, 9, payload, 1, length(payload))
    checksum = UInt32(0)
    for b in payload
        checksum = checksum * 0x00000021 ⊻ b
    end
    GC.@preserve frame begin
        p = Ptr{UInt32}(checked_pointer(frame, 8))
        unsafe_store!(p, UInt32(length(payload)), 1)
        unsafe_store!(p, checksum, 2)
    end
    return frame
end
@borrowck function decode(frame::Vector{UInt8})
    len, checksum = GC.@preserve frame begin
        p = Ptr{UInt32}(checked_pointer(frame, 8))
        (unsafe_load(p, 1), unsafe_load(p, 2))
    end
    length(frame) == 8 + len || throw(ArgumentError("the length is wrong"))
    payload = frame[9:end]
    c = UInt32(0)
    for b in payload
        c = c * 0x00000021 ⊻ b
    end
    c == checksum || throw(ArgumentError("the checksum is wrong"))
    return payload
end

@borrowck function scratch(n::Int)
    o = Owned{Int}(n)
    fill!(o, 0)
    for i in 2:n
        o[i] = o[i-1] + i - 1
    end
    last = o[n]
    drop!(o)
    return last
end

@borrowck function main(n::Int)
    r = Ring(16)
    total = 0
    for i in 1:n
        r.count == 16 && (total += take_front!(r))
        put_back!(r, i)
    end
    while r.count > 0
        total += take_front!(r)
    end
    message = [UInt8(i % 256) for i in 1:n]
    frame = encode(message)
    received = decode(frame)
    received == message || error("the message changed")
    frame[end] ⊻= 0x01
    ok = try
        decode(frame)
        false
    catch
        true
    end
    ok || error("the damage was not found")
    return (length(received), total, scratch(n))
end

#= mutant pointer_across_growth
rule: dangling_pointer
at: unsafe_store!(p, UInt32
demo: (try main(200); false catch; true end)
why: `append!` replaces the buffer, so the header is written into the old one.

-    frame = Vector{UInt8}(undef, 8 + length(payload))
-    copyto!(frame, 9, payload, 1, length(payload))
+    frame = Vector{UInt8}(undef, 8)
-        p = Ptr{UInt32}(checked_pointer(frame, 8))
-        unsafe_store!(p, UInt32(length(payload)), 1)
+        p = Ptr{UInt32}(checked_pointer(frame, 8))
+        append!(frame, payload)
+        unsafe_store!(p, UInt32(length(payload)), 1)
=#

#= mutant pointer_escapes
rule: dangling_pointer
at: unsafe_load(p, 1)
why: Nothing keeps the frame alive while the pointer is used.

-    len, checksum = GC.@preserve frame begin
-        p = Ptr{UInt32}(checked_pointer(frame, 8))
-        (unsafe_load(p, 1), unsafe_load(p, 2))
-    end
+    p = GC.@preserve frame Ptr{UInt32}(checked_pointer(frame, 8))
+    len, checksum = (unsafe_load(p, 1), unsafe_load(p, 2))
=#

#= mutant header_too_small
rule: bounds
at: unsafe_store!(p, checksum, 3)
demo: (try main(200); false catch; true end)
why: The third word is behind the eight bytes that were checked.

-        unsafe_store!(p, checksum, 2)
+        unsafe_store!(p, checksum, 3)
=#

#= mutant use_after_free
rule: use_after_move
at: last = o[n]
demo: (try scratch(3); false catch; true end)
why: The memory is gone. `Owned` also notices this at run time.

-    last = o[n]
-    drop!(o)
+    drop!(o)
+    last = o[n]
=#
