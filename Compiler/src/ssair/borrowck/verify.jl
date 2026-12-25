# A second look at the solution of the solver: the rules of interface.md, tested in one pass for each function. It does not find
# anything out itself, and does not share code with solve.jl or lower.jl. (Its package replaces this file. Until then, nothing passes.)

# Everything. An empty result is one of the conditions for a yes
verify(L::Ledger) = vcat(verify_rules(L), verify_links(L))

# Do the regions, modes and usable variables of `L.cfns` satisfy the rules S and R? This looks at nothing else
verify_rules(L::Ledger) = Refusal[refusal(0, :solution, "it is not written yet")]

# Do `L.cfns` belong to the bodies, tickets, rows and signatures of `L`, by the rules C?
verify_links(L::Ledger) = Refusal[refusal(0, :solution, "it is not written yet")]
