# 2691. Wait for the first field before running a proof macro

In Agda Prelude's fast exponentiation proof, `diff _ auto` builds
an order witness. The surrounding equality determines the hidden
difference used in its second field. Running the macro immediately
leaves an open variable in the normal form.

Use the existing postponed expression queue for a direct macro
identifier in the second argument of a constructor. Require a flexible
first argument and an equality goal. Save the operand and its original
domain so that the reflection interpreter can still see the checked
constructor telescope. Retry once the first argument becomes known.
Final settlement forces the ordinary check even if the argument stays
open. The retry runs outside argument planning so it cannot postpone
itself again. Restore the enclosing operand after each attempt.

Agda 2.8.0 and the checker accept a constructor whose projected index
must be zero. Both reject a proof of equality with zero when the index
must be one. The [replay](../bench/history/2026_12_19_constructor_proof_macros/README.md)
covers earlier successes. Both order witnesses in Numeric.Nat.Pow now
check. Quoting a lemma for congruence on line 77 remains open.
