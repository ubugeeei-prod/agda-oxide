# Named parameters in nested projections

Compare 055272503 (both22w) with the [alignment rule](../../../decisions/2393_nested_projections.md)
on top (named23a). Each [row](runs.tsv) uses the pinned release
OxCaml on a shared M5 Pro in a fresh process.

    /usr/bin/time -lp ag2o check --jobs 1 --include . --diagnostics compact FILE

Use the [test](../../../../agda-oxide/semantics/elab/clauses/copatterns_mixed_heads_test.ml)
with two named implicits, safe and cubical options and the imports
and Pair definition once. Repeat test with names test1 through test192.
Written spells out both names in every projection and returns n in
the last one. Plain omits both names throughout, keeping the type
and replacing each a and b on the right with zero. Name each module
and file after the control.

All outputs matched with 1,153 definitions in Written and 1,729 in
Plain. Mean instructions changed by −0.11% and −0.05%, respectively,
and mean peak memory by +0.07% and +0.12%. One Written candidate
took 8.26 s vs 0.08–0.28 s in the other runs. Keep it in the table.
In a [repeat](repeat.tsv), mean instructions changed by −0.25% and
−0.11%. Mean elapsed time was unchanged for Written and 15% higher
for Plain. There is no reliable speed claim.

The reduced positive with both names in the first projection and
neither in the second checks at 540 steps per mode. One fewer reports
resource exhaustion. The upstream module advances from an incomplete
record to a path endpoint mismatch at the same line. It remains outside
the coverage count.
