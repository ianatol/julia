# entry: main()
# verdict: no_violations
# hint: main h
# why: The finalizer only touches its own object and a synchronized global. `h` is dead after `level`, which is not
#      inlined and only borrows it, so the finalizer runs there. Stock Julia leaves it to the collector.

mutable struct Handle
    id::Int
end

const CLOSED = Threads.Atomic{Int}(0)

function close_handle(h::Handle)
    h.id = 0
    Threads.atomic_add!(CLOSED, 1)
    return nothing
end

@own ret=:fresh function open_handle(id::Int)
    h = Handle(id)
    finalizer(close_handle, h)
    return h
end

@own h=:borrow @noinline level(h::Handle) = h.id + 1

@borrowck function main()
    h = open_handle(41)
    return level(h)
end
