# Keep a projected let index in its checked family

A pair pattern in a local definition can bind an index whose type
reduces to a variable applied to a large proof. In
SharpElementsCoincideWithSpectralPoints the pair on line 586
exposed the full index of a compact basis. Keep the checked
family in this local signature under the same conditions as a
pattern lambda. Leave other let patterns on their own readback
path. The existing telescope escape check still applies.

Agda 2.8.0 with --double-check and all four release modes checked
the second projection at the first projection of its own pair and
rejected changing that index to true, with and without lossy
unification. The binders, records and applied module suites passed
25, 58 and 60 cases plus three differential cases. Equality's
Parametrised.Tests and Propositional checked 280 and 236 definitions.

The measurements isolate this change on 5e2c8d02f. The workspace
check stopped at the missing face_systems test on that revision.
A diagnostic build also needed compact solution readback and a
bounded termination scan to finish the file. No package credit here.

See the [control measurements](../bench/history/2026_12_23_projected_let_index/README.md).
