# From audit records to a table of rows. (Package P4 replaces this file. Until then, no record makes a row.)

# Reads a file of records. It is Julia code that only calls `audit(; ...)`, `maker(; ...)` and `needs(; ...)`
read_records(path::String) = Any[]

# The rows and makers of the records that are complete, and fit to exactly one method with the right fingerprint. All others are left
# out. `why`, if it is given, gets a pair of the id and the reason for each of those.
row_table(records::Vector{Any}, world::UInt, why::Vector{Any}=Any[]) = RowTable()

# A number that depends on everything in the method that the audit relied on, and on nothing else
fingerprint(m::Method) = throw(ErrorException("records.jl is not written yet"))
