# 2889. Recover a projected carrier before a local split

In Data.Ordinal.Properties the use of `eqsuc` supplies two hidden
well-orders. The domain of its first constructor pattern still reads
`?P .fst` at the final retry, with an equation equating that field to
a sum. A small example using a Boolean carrier in a dependent pair
has the same problem even without Cubical.

When a local helper reaches its final split with pending equations,
try the existing bounded, typed record expansion on the outer projection.
It checks the owner and field and skips frozen metas. Settle outstanding
obligations with deferral enabled only if expansion succeeded. Retrying
equations alone exposed the sum but left its motive's sort unresolved
in two-level mode. Neither expansion nor settlement uses the pattern to
select the carrier. Check the clauses, coverage and final goals as usual.

The regression test checks plain and Cubical inference, a missing
branch and an ill-typed branch. Agda 2.8.0 with double checking agreed
on acceptance and rejection. Could earlier settlement avoid a second
pass over the helper's telescope? See the
[measurements](../bench/history/2026_12_20_cubical_ordinal/README.md).
