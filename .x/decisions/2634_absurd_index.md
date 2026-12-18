# Recover a hidden split before a trailing absurd pattern

Agda 2.8.0's `-v tc.cover:25` trace for Club's `val-nf` first tries the
value proof. That split leaves an uncovered application. Agda then tries
the term index inferred from the first constructor. In the application
branch only the later clauses remain, so reduction evidence can split
before the value proof. The usual empty telescope check then suffices.

Keep [the split heuristic](0615_choose_coverage_splits_as_upstream.md)
and the one-step empty telescope check. For bodyless clauses ending
in an absurd case, consider a hidden, relevant data index only when
the written split would miss a case. Require a fresh field in the
first inferred index constructor and a distinct inferred head in every
later row relative to the first. Filter by these heads in each branch
of the ordinary split. The clause checker still checks each absurd
left-hand side independently.

Agda and the native tests accept a leaf containing a natural number.
They reject a closed leaf, which only generates a dot pattern, and
an additional reduction that makes the missing case inhabited. Clause,
pattern, definition, copattern and declaration tests passed, including
the coverage differential. See the [Club runs](../bench/history/2026_12_19_absurd_index/README.md).

How should inferred index patterns be shared with coverage when several
rows have the same outer constructor and differ in nested fields?
