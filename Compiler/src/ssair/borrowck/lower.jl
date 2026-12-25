# From tickets to operations. (Package P3 replaces this file.)

# Pushes the `CFn` of `fn` to `L.cfns`, and sets `fn.cfn`
lower!(L::Ledger, fn::KFn) = throw(ErrorException("lower.jl is not written yet"))

# Fills `L.cfns`: first one function for each of `L.order`, with the same numbers, then rows and trusted methods that they call
lower_all!(L::Ledger) = throw(ErrorException("lower.jl is not written yet"))
