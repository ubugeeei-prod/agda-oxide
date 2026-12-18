# Preserving proof heads across refined operands

A refined earlier operand can prevent reconstruction of the full proof
type. Recover only the fixed head at the corresponding position in the
checked function telescope. Restore the traversal depth before falling
back and keep the arguments opaque.

For a local function applied to one argument in a generated with clause,
use its checked slot type. A pattern can alias the function, so its slot
need not hold a variable of the same index. Require a fixed datatype
matching the inferred head in the second explicit domain.

Agda 2.8.0 agrees on the alias example, its changed index, and the
function field example. All 98 metaprogram cases and the differential
pass. The remaining failure in Numeric.Nat.DivMod is a typed let
binding on line 51.

See the [control measurements](../bench/history/2026_12_18_refined_proof_operands/README.md).
