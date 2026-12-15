# Solved signature control

Repeat the [signature workload](../2026_12_15_signature_queries/README.md)
with the development build of c039eb5da (dict, the dictionary change on
34773d409) and 74d10bfa3 plus signature instantiation (solved). The
latter includes the intervening record-field check. The source uses an
alias and no records. Both builds check 302 definitions with identical
output. Across [eight alternating pairs](samples.csv), mean retired
instructions rose 0.04% and mean maximum RSS fell 0.09%. At 10 ms
resolution every pair tied in elapsed time. This measures the existing
closed-alias case only.
