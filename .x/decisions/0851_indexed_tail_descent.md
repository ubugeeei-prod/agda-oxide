# Preserve rigid indices in reconstructed recursive tails

At `dd2d1c5d` the standard library v2.4 lemma `lookup-⨀` failed
termination checking. In the pattern `ρ ◅ (ρ′ ◅ ρs′)` the starting
and ending indices of the inner constructor were represented by
fresh variables. The call reconstructed the same tail with its
actual endpoints. Agda 2.8.0 checks the file. Its
`Agda.Termination.TermCheck.subTerm` compares the constructor
arguments, including the variables determined by the split.

Retain indexed parameter and field types during the termination walk.
For ordinary splits require the existing linear index certificate,
and reuse a direct target field only when its matched index is a bare
variable from the preceding context. Build the nested constructor from
those fields before refreshing the surrounding environment. This
preserves the equated indices without dropping hidden arguments from
the comparison. The broader treatment of size expressions remains
specific to sized types.

Pinned Agda and agx accept the two- and three-step reconstructions.
Both reject rebuilding the entire original argument, adding a step,
and substituting the outer starting index in an otherwise identical
tail. The three affected standard library roots pass the original
termination check and stop at the nested module application on line
488. That separate failure remains open.

[Paired control](../bench/history/2026_12_12_indexed_tail_descent/README.md)
covers indexed pattern matching on a shared successful workload.
