# Resolve the result family before applying a composed path

[Cubical Mini's dependent composition](https://github.com/cmcmA20/cubical-mini/blob/fba95bc9622375fa5920851f13e7492f1adaf36e/src/Foundations/Path/Base.agda#L49-L57)
uses `(p ∙ q) i` in a path family. The operation comes from an
instance of `Comp`. Two arguments determine the input relations, but
the output relation is still an applied metavariable when the
checker reaches `i`.

Tracing the failed trial showed that `Trans-Path` matched both path
arguments. The checker had already imposed a guarded function type
on the result. Waking that equation asked for a path type to equal
`I → A` and discarded the candidate.

Before refining an applied flexible type to a function, try the
existing indexed instance lookup in cubical mode for an unnamed
explicit argument. It only considers pending evidence in this
application whose class directly takes the unknown result family.
It charges the search to the current budget. Restart application
checking only when the blocking metavariable has been solved.
Ordinary lookup still checks the evidence, including when a common
index can be inferred before a witness is selected.

A revealed path uses the standard interval application rule. A
revealed function uses the ordinary binder check. This preserves
endpoint checking and keeps path and function types distinct.
Whether an ambiguous family can be resolved by a later expected
type remains open.

[Package, controls and performance measurements](../bench/history/2026_12_16_path_result_instances/README.md)
