# Retain completed calls in both indices of a split relation

In TypeTopology's Circle induction proof, refreshing the result of
`decode-encode` after matching reflexivity duplicates the expansion of
the two indices of MLTT's identity type. Its single constructor takes
one field. This family uses two indices, unlike the built-in equality
with its first endpoint as a parameter.

Extend [the data parameter case](3560_split_data_parameters.md) to this
shape of completed non-record family. The shape selects a readback
strategy only. It implies no equation between the indices. Re-evaluate
the retained calls with both arguments in the refined environment and
keep the same scope fallback and restrictions on unfolding and macros.

An initial example left the hidden index to inference and spent its
budget assigning a metavariable. Supply the argument explicitly to
isolate branch refinement. At depth twelve the previous release ran
out of steps at 6,500. All four modes now check the example at this
limit. When either index alone changes to a successor, reject the
zero witness. Agda 2.8.0 with `--double-check` agrees on the positive
and both negative cases.

A diagnostic build with extra fuel reached later conversion work
instead of exhausting the local heap guard during branch refresh.
No limits change here and no coverage is claimed for Circle. Can
conversion reuse the repeated comparisons of retained arguments?

See the [control measurements](../bench/history/2026_12_22_split_relation_indices/README.md).
