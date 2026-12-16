# Check equivalence operations with their actual carriers

Agda checks `EQUIV`, `EQUIVFUN` and `EQUIVPROOF` against dependent
types in `Agda.TypeChecking.Rules.Builtin`. Permit definitions outside
the embedded library only in Cubical mode and only with a complete
function body. Compare the universe join, carrier visibility, the
forward map and the full extension type, including the orientation
of the path in the fiber. Use the operation identities visible to the
module. Reserved modules still require the original source.

A bare first projection can supply the forward map. Check its owner
against the bound Sigma record, open the expected function type under
four fresh parameters, and check that the equivalence domain reduces
to this record. Specialize the projection with the record's four
arguments and compare the resulting type against the entire required
map type. Use the checked projection when constructing the fiber.
This also avoids assuming that every Sigma instance has a function
as its first component.

A closed name remains usable in a parameterized module. Reject a
definition that captures module parameters, even when their types
happen to reproduce the expected hidden level arguments.

[Verification and costs](../bench/history/2026_12_16_equivalence_operations/README.md)
