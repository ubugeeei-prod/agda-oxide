# Proof macros on the left of a path composition

The [operand order](../../../decisions/2727_binary_path_macros.md) passes the head instance tests, including the
new positive and negative case, and the quotation, head operands, head
application, instances, elaboration, expression, metaprogram and definition
suites. Meta.Regularity still fails at line 213 and is excluded.

[Alternating one-job release checks](controls.tsv) of Cubical Mini
Data.Truncation.Propositional.Properties agreed on 75 definitions in
reference mode. A at aca9c2240 averaged 3.78 seconds user CPU with peak
RSS 171,065,344 bytes. B with this change averaged 3.73 seconds with
peak RSS 170,033,152 bytes. Other checks ran concurrently.
