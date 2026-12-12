# Keep fixture rows with their collection

Two runs can exchange which files pass without changing the number of
acceptances, rejections, warnings or incomplete checks. At `e191a10f` the
comparison accepted the first run's outcome file alongside the second
run's summary and silently lost both transitions in a two-file regression.

Record `outcomes_sha256` in each fixture summary after closing its row file.
Check it against the bounded bytes passed to the JSON parser. This prevents
a second read from comparing the digest of a different file. The check
binds the row bytes to that run's summary. The two runs can have different
digests. No new dependency is needed because collection already uses
`sha256sum` for the checker and manifest.

Use the same accumulator for collection and comparison, including the
count of accepted files that printed warnings. Check revision agreement for
each common checkout, including dependencies such as the standard library
when checking agda-categories. A full report may list unrelated checkouts
that are absent from a focused run.

Older schema 1 reports can lack a row digest or a warning count. Verify
these fields when present. For older snapshots, equal counts and paths
alone cannot establish which run produced the rows. Neither comparison
authenticates the report itself.

The stale-file regression failed before this change. All eleven corpus
cases passed with `dune runtest -j 2 .x/bench/corpus_test`, including the
retained full and focused agda2hs snapshots, duplicate and inconsistent
pins, stale warning counts and the mixed legacy comparison.
`dune build -j 2 @.x/bench/fmt` passed.
