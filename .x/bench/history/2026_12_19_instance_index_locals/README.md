# Infer action indices with untyped locals

The [index probe](../../../decisions/2745_instance_index_locals.md) passes 157 instance cases and the
meta, quotation, head, elaboration, expression, metaprogram and
definition suites. No new paths were counted.

[Eight reference checks](controls.tsv) of Logic.Omniscience
agreed on 61 definitions with one job. Mean user time was 3.835
seconds on 18bd22a7e (A) and 3.765 seconds with this change (B).
Peak RSS was 174,129,152 and 171,556,864 bytes respectively.
Other work ran concurrently.
