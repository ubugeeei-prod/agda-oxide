# Compare solved type universes before joined levels

In [truncation images](https://github.com/UniMath/agda-unimath/blob/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817/src/foundation/truncation-images-of-maps.lagda.md#L73-L89)
a dependent pair determines the carrier of an equivalence. Its universe
is the join of the two component levels. Comparing the equivalence
results before reading the sort of the inferred carrier can lose that
information. The remaining level constraints only say that both
`i ⊔ j` and an unknown `m` equal the maximum of all three levels.

Agda 2.8.0 with `-v tc.meta.assign:12` compares the level while assigning
the pair type. Do that part of the pending type checks before comparing
applications of the same definition with a joined level operand. Check
only the first eight eliminations of either reversed spine. A miss
leaves the ordinary comparison in charge. Inspect at most the sixteen
most recent obligations, charging work for each.

Read the solution under its own context. It must have a defined head
with an inferable finite universe. Compare an open level with a level
metavariable or a maximum with multiple atoms. Use a unification trial
so a failed or postponed attempt rolls back. Keep all original
obligations for the normal check. Skip this step during operand capture,
rewriting, cumulativity and cubical checking.

A generic rule equating mutually bounded joined levels also made the
package pass, but inferred a level from two separate reflexivity proofs
where Agda 2.8.0 leaves the argument unresolved. The
[regressions](../../agda-oxide/semantics/elab/constraints/metas_solutions_test.ml)
keep that distinction and check the computed universe on both written
and named pairs. Earlier settlement of every obligation also broke
`foundation/homotopies-morphisms-arrows`. Keeping only the relevant
sort comparison avoids that regression.

The two search bounds are a completeness limit. Measure deeper
telescopes separately before expanding them.
[Package, differential and performance evidence](../bench/history/2026_12_16_solution_universes/README.md)
