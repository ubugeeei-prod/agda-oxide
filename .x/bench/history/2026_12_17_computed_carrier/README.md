# Splitting on a computed carrier

[Decision 2362](../../../decisions/2362_computed_composition_carrier.md)
changes a single case of the evaluator. The reference checker on Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f` advances from the winding
homomorphism at PinSn 177 to the reflexivity proof at 271. Degree also
reaches that import failure. Neither root contributes to coverage.

[Raw controls](controls.tsv) use the pinned release compiler at
`e72ac1a50` (sm17m) and that tree with the carrier case (pin17j).
Each row checks one original module in a fresh process with
`ag2o check --jobs 1 --include . --diagnostics compact` from the
fixture root. The runs use ABBA order and compare stdout exactly.

Mean changes on S1.Base and Homotopy.Group.Base respectively were
−10.93% and −5.91% elapsed, −0.80% and −2.43% user CPU, +0.03% and
+0.70% maximum RSS, and −0.003% and +0.005% retired instructions.
Other builds shared the host. Two samples per build do not establish
a speed improvement.
