# Share nested operations when reading a pair solution

In Equality's `Modality/Left-exact.agda`, checking the local lemma
in `Connected-→-Σ-map→Π-Connected-→` asks for a pair in the full
context. The last field is a retained binary operation applied to
another call of the same operation. Renaming a single solution
passed 93 million visits in a diagnostic build. Bounding each
individual unfolding still leaves repeated argument trees on
the retained spines.

Use the [shared solution reader](3421_blocked_solution_readback.md)
for this shape in unique inference. Inspect the last two applications
in constant space without forcing the operands. Head identity only
chooses a reader. Read both fields, including the entire image of
the call, and fall back to renaming on a scope or occurrence failure.
Keep the exclusions for operand capture, rewriting and lossy inference.
A general cap of 65,536 nodes on full reads left an implicit argument
unsolved in `Equivalence.agda` at 1187:7. Discard that trial.

The new test covers shared syntax, a final occurrence of the target,
escaping variables in both fields, distinct heads, a single call and
lossy inference in all four modes. The workspace check passed 9,814 tests and
476 specifications. The two tactics, Modality/Basics, Church
truncation and the structure identity application still check in
reference mode.

For Left-exact the external guard stopped release e2f3ee568 above
1,640,000 KiB at a sample of 1,660,192 KiB after 41.55 user seconds.
This gives no verdict for that run. With the same inputs, default
budgets, one job and GC setting o=25 the new reference run checked
1,348 definitions in 24.03 user seconds at 675,069,952 bytes peak
RSS. Cached, native and projection modes agreed. Agda 2.8.0 checked
the pinned root too. Can the same strategy handle repeated operations
in larger records? No extension to those cases here.

On Substitution the mean user CPU rose 4.8% and then 0.4% in the
repeat. On Function-universe it fell 1.6% and 3.9%. Mean instruction
counts changed by less than 0.2% on both controls.

See the [control measurements](../bench/history/2026_12_23_nested_operation_readback/README.md).
