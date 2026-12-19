# Recover the family type of an eta-expanded dependency

In the computation rule for `◯Π◯≃◯Π`, the type of a generalized
argument contains an inferred family. Solving the original family
argument to `λ x → ?B Γ x` leaves the new meta under a binder.
Its local result type alone cannot supply the family parameter.

Use the original obligation at the outer scope when its solution
applies that exact meta to the full context followed by the fresh
variable. Check the original spine, bound slots and the relevant
explicit function type ending in a universe. Skip rewriting.
This retains the dependent argument even for a nonconstant family.

The reduced use site supplies the domain and family separately.
Agda 2.8.0 with double checking and the native regression accept it
and reject replacing the family with the constant domain. The pinned
Equality module passes the former failure at 3084 and exhausts the
default step budget. It remains uncounted. The controls isolate this
change on `b2349f4c7`. Substitution used 0.9% more mean CPU time
and Function-universe used 11% less under variable load.

See the [control measurements](../bench/history/2026_12_20_eta_family_obligations/README.md).
