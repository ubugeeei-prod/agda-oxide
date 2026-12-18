# Inferring the shared endpoint of a mapped proof

For an equality chain whose first step applies an infix operator to
a macro, let the following proof supply the intermediate endpoint.
Use the existing delayed operand path for an explicit proof of equality.
A mapped reflexivity proof now sees both indices, and the final check
still rejects the same term with a changed right endpoint.

Agda 2.8.0 with double checking agrees on both reduced cases. The two
congruence proofs at lines 17 and 24 of Numeric.Nat.DivMod now check.
The next rejection is a recursive call in modLessAux.

See the [control measurements](../bench/history/2026_12_18_mapped_proof_endpoint/README.md).
