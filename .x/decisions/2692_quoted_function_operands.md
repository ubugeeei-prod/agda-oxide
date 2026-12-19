# 2692. Reflect a function head with opaque operands

A congruence tactic in Numeric.Nat.Pow needs to distinguish variables
from applications. It can pass a lemma back to the checker without
observing every inferred argument. Withholding the entire lemma when
one inferred index lacks syntax prevents that distinction.

For a checked function or primitive application, walk its declared
telescope. Instantiate each successive domain with the actual argument.
Leave an argument opaque when its syntax cannot be recovered. Drop
only the enclosing module prefix supplied by its own rigid variables.
Keep the exclusions for lets, projection heads, pattern lambdas and
path application. A nested tactic can also supply a checked solution
to a hole. Reuse its source only at the stored level, for the exact
hole application and after checking conversion again.

Agda 2.8.0 and the release checker agree on the two arguments visible
under a module parameter and reject a one-argument match. A native
test also rejects counting the module parameter as a third argument.
The metaprogram, instance and elaboration suites passed. The
[package checks](../bench/history/2026_12_19_prelude_fast_power/README.md)
exercise both direct lemmas and nested tactics. General recovery of
syntax for inferred indices remains open.
