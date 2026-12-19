# 2759. Product goals for proof macros

A macro in an independent argument can inspect a dependent product
before the next argument has determined its carrier. In cubical mode,
schedule explicit product goals with the indexed proofs. The existing
delayed check supplies the actual function spine, so inferType can
retrieve the written domain after the eager operands have been checked.
Keep hole checking and restricted reduction unchanged.

Agda 2.8.0 and the release checker accept a macro returning a function
on Box Nat when the next map is the identity on Nat. Both reject a
function on Box Bool. Ten native elaboration suites passed.
Cubical Mini's quotient eliminator still needs reduction of a product
expressed by a record field. See the
[control](../bench/history/2026_12_19_product_macro_operands/README.md).
