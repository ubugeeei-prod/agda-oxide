# Keep the outer pair of eager operands shared

The [spine collector](3680_paired_application_arguments.md) starts
after evaluation of the outermost argument. When the application ends
in A B A B, the collector sees only A B A. Reuse the already computed B
for both slots when both syntax nodes repeat by identity. Exclude a
discarded operand and keep the ordinary interval dispatcher, which can
skip a prefix at an endpoint.

The four evaluators check argument order, sharing under different
environments, path dispatch, capture, demand and active rewrite rules.
The incremental check passed 9,833 native tests and 477 specifications.

In a one-job reference replay of Equality's Container with
`OCAMLRUNPARAM=o=25`, A stopped at 456:22 after 68.73 user seconds
and 695,205,888 bytes peak RSS. B reached 461:10 after 78.11 user
seconds and 675,905,536 bytes. Both exhausted the step budget.
Where else does evaluation reconstruct a shared proof?

See the [control measurements](../bench/history/2026_12_23_outer_operand_pair/README.md).
