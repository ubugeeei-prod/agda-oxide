# Check actions after their local relation is known

The [local operand change](../../../decisions/2744_local_relation_operands.md) passes 165 expression
cases, 156 instance cases and the meta, quotation, head, elaboration,
metaprogram and definition suites. No new package path is counted.

[Alternating single-job reference runs](controls.tsv) on c7bfe9fe4 (A)
and with this change (B) agreed on 61 definitions for Logic.Omniscience.
Mean user time was 3.835 and 3.800 seconds. Peak RSS increased from
173,096,960 to 173,113,344 bytes. Other work ran concurrently.
