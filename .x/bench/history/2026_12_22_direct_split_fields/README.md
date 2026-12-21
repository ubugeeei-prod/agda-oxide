# Reuse fresh field types in direct unindexed splits

The [ABBA controls](controls.tsv) compare release `1d1abfbf1`
(`tt328n`) to this change (`tt332n`) with one job, reference evaluation,
compact diagnostics, default limits and `OCAMLRUNPARAM=o=35`.

Both builds checked 12 definitions in a local split on a choice of
two proofs. At depth eleven the indexed family builds a binary tree.
Mean retired instructions fell from 423,194,272 to 142,526,493 and
peak RSS fell from 31,113,216 to 17,661,952 bytes. The smaller explicit
argument control used 0.11% more instructions and 16,384 more bytes.
Both rejected the incorrect index and the missing proof with unchanged
diagnostics. Agda 2.8.0 with `--double-check` agrees on acceptance.
On `Locales.PerfectMaps` the count stayed at 399 definitions. Mean
user time rose from 1.415 to 1.420 s, peak RSS from 125,960,192 to
126,156,800 bytes and mean retired instructions by 0.04%.

## Failure of trichotomy

On `d6d49c82b` the RSS monitor stopped the reference run after
47.38 s user time at 3,820,306,432 bytes peak RSS. Extending the
readback of completed calls alone still reached the guard. The new
build checked 384 definitions in each mode. Reference took 31.46 s
user time at 538,624,000 bytes peak RSS with `OCAMLRUNPARAM=o=25`.
No interrupted run contributes to coverage.

In the local example the old build exhausted 6,500 steps. The new
build succeeds in all four evaluators and still exhausts 200 steps.
Release lint, 2,503 named cases and 30 module system HIR comparisons
passed.
