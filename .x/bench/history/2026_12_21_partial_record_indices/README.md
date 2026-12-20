# Compare unchanged projections in partially refined indices

In standard-library-meta Tactic.Derive.DecEqFast the initial record
change moved the first error from line 195 to line 208. After other
reflection improvements, the parameterized form cleared the matching
error at line 384. Each positive reduced example passed the release
checker and Agda 2.8.0 with `--double-check`. Both reject recursive
fields, records without eta, an incorrect result and a disallowed
split under `--without-K`.

Each reference control checked Tactic.ReduceDec (35 definitions)
with one job, compact diagnostics and the three manifest include roots.
The [first control](control_4.tsv) at 78c980aef with delayed reflected
clauses compares unparameterized field support against its parent.
Mean user time fell from 5.740 to 5.465 s and maximum RSS rose from
353,304,576 to 353,828,864 bytes. The [parameter control](control_11.tsv)
compares the later reflection build at e8c7e5cfa before and after
support for shared parameters. Mean user time was 5.585 and 5.555 s,
maximum RSS 352,092,160 and 351,485,952 bytes. Both runs were under
concurrent load.

The integrated build with the captured pair refresh in decision 2965
passed all 97 native index cases.
