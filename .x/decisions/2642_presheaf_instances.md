# Compare instantiated methods at their inferred class

The layered presheaves use two actions on substitutions. One implements
weakening directly. The other dispatches on a layer and computes the same
action at layer one. Requiring identical syntax while the class family
was still open left both proofs blocked.

For competing instances with inferred arguments and constructor witnesses,
keep the inferred class type from each trial only if it contains no metas.
Check the two types for conversion without committing assignments. Compare
the methods at that common type, using type-directed equality only for
settled trials. The existing commit path still checks the chosen instance.
Keep the old guard for fixed overloads. Removing it accepted two unrelated
Monad declarations in the pattern lambda test that Agda rejects.

Agda 2.8.0 and the checker accept the matching actions and reject the
variant with a different operation. The [four affected paths](../bench/history/2026_12_19_presheaf_instances/README.md)
were already counted. Can a comparison retain less than a full class type
when a method has many parameters?

The [colocated example](../../agda-oxide/semantics/elab/constraints/instances_witness.agda)
proves by reflexivity that the two record witnesses agree at the
selected layer. This models conversion after specialization. The
candidate trials and rejection of a distinct method are exercised in
the native test suite. Agda 2.8.0 with `--double-check` and the release
checker accepted the specification. All 140 instance cases passed.
