# Rules that are not needed for memory safety. (Package P3 replaces this file.) It can only add violations and lints.
policy!(L::Ledger) = L

# The text of a violation for the user
message(L::Ledger, c::CFn, v::Violation) = v.text
