# Recover a projection beside a reconstructed eta pair

In Equality's Function-universe a motive receives the forward map,
a proof and the reconstructed evidence of an equivalence. Its result
projects evidence from a different parameter. During the final retry,
keep the unique bare receiver of that result and rename the projection
chain in its slot. Require other arguments to have distinct heads from
the receiver or to reconstruct another variable's relevant eta pair.
Check both field identities and the entire remaining spine. Stop after
eight nested pairs. No inference rule for general constructors changes.

Agda 2.8.0 with double checking and the new build accept the small
dependent application in the regression. Both leave the motive open
when the pair rebuilds the result receiver and reject an explicit
wrong projection. The old build left the first motive open too.

Agda 2.8.0 accepted the pinned module with the manifest flags and
roots in a separate export. The reference check advances from line
2032 to an opaque signature at line 2475. There is no coverage credit
for this partial check. The substitution control averaged 0.0100 s
more user CPU and used at most 180224 more resident bytes.

See the [control measurements](../bench/history/2026_12_18_independent_eta_projection/README.md).
