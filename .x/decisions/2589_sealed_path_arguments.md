# Infer the arguments of a sealed path under eta

In Cubical Mini's Foundations.Equiv.Reasoning, a reversal exposes
a path lambda on one side and a sealed composition on the other.
The [original comparison](2176_sealed_path_eta.md) required all
arguments to agree before checking either endpoint. A smaller case
compares the paths λ i → line b i and line true with b still open.

Keep that read-only comparison first. When solving is allowed,
compare the prefixes as applications of the same sealed function.
Use the resulting telescope to check all four arguments of PathP
against the eliminator. Preserve the requirements for the newest
point, matching blocker and exact spine shape. Skip this inference
during operand capture and rewriting. Roll back assignments and
equations together on failure. A join of levels can still depend
on the surrounding composition. Requiring an immediately settled
trial handled an explicit outer composition but missed the original.

The [model](../../agda-oxide/semantics/core/unify/unify_faces.agda) derives agreement at every point
given equality of the arguments and both endpoint equations.
The native cases exercise read-only conversion, rollback on either
wrong endpoint and successful inference. Agda 2.8.0 and the release
checker agree on both orders of the small example and reject a
different argument at the other end of the equality.

[Four package checks and costs](../bench/history/2026_12_19_sealed_path_arguments/README.md)
