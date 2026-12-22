# Keep completed families in inferred local equalities

An unannotated local lambda in BinarySystems.TypeOriginal compares
two points of an indexed family. Quoting its inferred codomain
expanded both endpoints before the signature was available. Opening
the signature later repeated the expansion.

Use the existing local signature operation before closing a nested
lambda whose result is a completed two-index relation with one
constructor. For unique inference require an ordinary unfolding
context without macros or endpoint readback. Keep the existing
guards for shadowing, local type deferral, face and line checks.
Lossy inference follows its existing rule.

Agda 2.8.0 accepted the inferred proof at its argument and rejected
a successor in its place. The four evaluator modes agree on the
small cases and check the depth-13 tree within 10,000 steps. The
earlier reference checker exhausted 35,000 steps and the new one
passes at 6,500. All 246 focused tests passed. The pinned original
binary system and its index now check in all four modes. The effect
on other shapes of inferred equality remains open.

See the [control measurements](../bench/history/2026_12_22_local_equality_families/README.md).
