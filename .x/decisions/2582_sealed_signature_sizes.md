# Solve local sizes before sealing a signature

Replaying the 65 checked Equality files at 7265f84c7 exposed a
regression in [M](../bench/history/2026_12_19_equality_m/README.md).
The first failing build in the replay was 55c6a3d57. With the
[corrected polarity](2579_sized_field_levels.md), a comparison of
two tails can leave an inequality for the size graph. The signature
of a local lemma inside an opaque block must already be complete
before its clauses are checked.

Finish the comparisons added by that signature before inspecting its
unsolved variables. Save the previous list and locate that same tail
in the new list. Restore the enclosing comparisons after solving,
including on failure. If a nested solver replaced the list, leave
the work pending. A sealed declaration still fails on open holes.

One further comparison involved the same size projection on both
sides. The graph cannot represent a projection. Use read-only
conversion to establish reflexivity for two such expressions. Keep
the ordinary constraint when conversion fails.

Agda 2.8.0 and the release checker accept the local tail equality
and the projected identity. Both reject forcing at the strict upper
bound and substituting the size of another record. The 43 size
cases, 79 declaration cases and the size, mutual block and sealing
differentials passed. See the [replay and controls](../bench/history/2026_12_19_sealed_signature_sizes/README.md).
