# A literal split covers through its fallback

`split_literal` in `clauses.ml` splits a column of literal patterns into a
branch for each literal that some row names and a fallback branch. A
literal branch takes the rows with that literal and the rows without a
literal in the column. The fallback takes only the rows without one. It is
compiled on its own and must cover. The coverage model of
[decision 0456](0456_coverage_split_soundness.md) has no literals.

[`clauses.agda`](../../agda-oxide/semantics/elab/clauses/clauses.agda), module
`LiteralCoverage`, models columns of literals, written as numbers, with
patterns that are a literal or a variable. It splits the first column the
same way. It proves:

- `cover-sound`: when the checker succeeds, every list of values matches
  some row. Every value can reach the fallback, and the fallback must
  cover, so the proof needs no case on whether the value is named.
- `fresh-unmatched`: if no row has a variable in the first column, a value
  one larger than the sum of the named literals matches no row. A finite
  list of literal clauses never covers a literal type, so a catch-all is
  required.
- `no-fallback-rejected`: the checker refuses such a matrix, because its
  fallback has no rows. Two evaluated examples show a definition rejected
  without a catch-all and accepted with one.

Agda reads natural-number literal patterns as constructors once `NATURAL`
is bound, so the model is about the other literal types, such as strings
and characters. It omits constructor columns, types, and the order in
which literal and fallback rows are merged; that order decides which row
is chosen, not whether one exists. It runs on fuel. This is a
specification proof about the model, not a refinement proof of
`clauses.ml`.
