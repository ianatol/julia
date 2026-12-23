# entry: main(20)
# bench: main(5000)
# result: (8000, 0)
# about: Accounts behind a lock, used by many tasks, with statistics in atomics and a log.

using Base: Locked, with_lock

mutable struct Account
    const id::Int
    balance::Int
    const history::Vector{Int}
end
@own a=:mut function change!(a::Account, amount::Int)
    a.balance + amount < 0 && throw(ArgumentError("insufficient funds"))
    a.balance += amount
    push!(a.history, amount)
    return nothing
end
@own accounts=:mut function transfer!(accounts::Vector{Account}, from::Int, to::Int, amount::Int)
    change!(accounts[from], -amount)
    change!(accounts[to], amount)
    return nothing
end

struct Bank
    accounts::Locked{Vector{Account}}
    failed::Threads.Atomic{Int}
end
@borrowck open_bank(n::Int) = Bank(Locked([Account(i, 1000, Int[]) for i in 1:n]), Threads.Atomic{Int}(0))

@borrowck function customer(bank::Bank, seed::Int, n::Int)
    x = seed
    for _ in 1:n
        x = mod(x * 1103515245 + 12345, 2^31)
        from, to, amount = x % 8 + 1, (x >> 8) % 8 + 1, x % 50
        try
            with_lock(accounts -> transfer!(accounts, from, to, amount), bank.accounts)
        catch
            Threads.atomic_add!(bank.failed, 1)
        end
    end
    return nothing
end

@borrowck function main(n::Int)
    bank = open_bank(8)
    tasks = [Threads.@spawn(customer(bank, seed, n)) for seed in 1:6]
    for t in tasks
        wait(t)
    end
    total = with_lock(accounts -> sum(a -> a.balance, accounts), bank.accounts)
    ok = with_lock(bank.accounts) do accounts
        all(a -> a.balance == 1000 + sum(a.history), accounts)
    end
    ok || error("the history is wrong")
    return (total, bank.failed[] > 6n ? 1 : 0)
end

#= mutant leaves_the_lock
rule: use_after_move
at: with_lock(accounts -> accounts
why: The accounts are used after the lock was released.

-    total = with_lock(accounts -> sum(a -> a.balance, accounts), bank.accounts)
+    total = sum(a -> a.balance, with_lock(accounts -> accounts, bank.accounts))
=#

#= mutant plain_counter
rule: use_after_move
at: customer(bank, seed, n)
why: The tasks share a counter that is not atomic.

-    failed::Threads.Atomic{Int}
+    failed::Base.RefValue{Int}
-@borrowck open_bank(n::Int) = Bank(Locked([Account(i, 1000, Int[]) for i in 1:n]), Threads.Atomic{Int}(0))
+@borrowck open_bank(n::Int) = Bank(Locked([Account(i, 1000, Int[]) for i in 1:n]), Ref(0))
-            Threads.atomic_add!(bank.failed, 1)
+            bank.failed[] += 1
=#
