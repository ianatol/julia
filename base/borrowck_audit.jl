# This file is a part of Julia. License is MIT: https://julialang.org/license

# The audit records of the borrow checker: which methods of Base it accepts without reading them, for which types, and why. This is data only. It is not
# evaluated: Compiler/src/ssair/borrowck/records.jl reads it, and drops each record that is not complete or whose method, or any method below it, has changed
# since somebody read it. A method without a record is refused, or read like the code of a user.
#
# `audit(...)` is a row: calls of the method are accepted, but its body is not judged. `maker(...)` allows a method, whose body is read, to create
# one type of Base with `new`. `needs(...)` only improves a message.
#
# Records are made and renewed with contrib/borrowck/audit.jl, one at a time. A record needs two readers, `by` and `second`. The second one starts with
# `audit.jl code ID`, which does not show the reasons of the first one. `dead` (calls that are never reached for these types) has a reason from each of them. Do not change `fp`, `below` or `env` by hand.
#
# There are no records yet.
