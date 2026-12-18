# Reading a constructor proof from the generated result

A constructor such as right takes a field whose type is a parameter
of the datatype. For its first explicit field, match the parameter
position in the signature and the generated result. Require the
same domain value from the actual clause target. Reuse the slot
permutation check and expose only the verified datatype head.

Agda 2.8.0 with double checking sees LessNat in the comparison branch.
Both checkers accept a wrapped equality alias and reject a successor
endpoint. All 110 metaprogram cases and the reflection differential
pass. Numeric.Nat.Prime reaches divide-bigger at line 190.

See the [control measurements](../bench/history/2026_12_18_generated_parameter/README.md).
