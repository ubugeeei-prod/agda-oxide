# Any choice of split column keeps coverage sound

[Decision 0456](0456_coverage_split_soundness.md) proved that a covering
split tree leaves no closed value unmatched, but its model always split the
first column. It stated without proof that Agda's choice of column, the
leftmost constructor pattern of the first row, affects only which
definitions are accepted. `clauses.ml` follows Agda's order.

[`clauses.agda`](../../agda-oxide/semantics/elab/clauses/clauses.agda), module
`SplitOrder.Coverage`, now has `Choice pick`. The strategy `pick` sees the
column types and the rows and returns a column. `pull` moves that column
to the front of every row, of the values, and of the types, and the split
proceeds as before. The section proves:

- `matches-pull`, `typed-pull`: moving the same column in a row and in the
  values keeps whether they match. Moving it in the values and the types
  keeps the values well typed.
- `cover-at-sound`: for every strategy, an accepted definition leaves no
  closed, well-typed argument list unmatched. The strategy decides only
  which definitions are accepted.
- `leftmost` is Agda's strategy. `cover-leftmost` and
  `cover-leftmost-sound` instantiate the theorem with it, and
  `ColumnExamples` evaluates it on a Bool function that matches its second
  argument first and on one that misses a case.

The model keeps the omissions of 0456: absurd pattern syntax, literal
patterns, indexed families and their unification, the empty-branch proofs
of `clauses.ml`, and the split tree as a data structure. It runs on fuel.
This is a specification proof about the model, not a refinement proof of
`clauses.ml`.
