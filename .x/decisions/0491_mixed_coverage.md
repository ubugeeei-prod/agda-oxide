# Constructor and literal columns covered together, with absurd patterns

The coverage model of [0456](0456_coverage_split_soundness.md) and
[0467](0467_coverage_split_column.md) splits only constructor columns. The
model of [0468_literal_split_fallback](0468_literal_split_fallback.md)
splits only literal columns. Real definitions mix the two, as in
`f true _ = …; f false "a" = …; f false _ = …`. They may also have absurd
clauses, as in `g (inj₁ ()); g (inj₂ s) = …`.

Module `MixedCoverage` of
[`clauses.agda`](../../agda-oxide/semantics/elab/clauses/clauses.agda) checks such
a matrix in one model. Each column has either a datatype, split into one
branch per constructor, or a literal type, split into one branch per named
literal plus a fallback. An absurd pattern matches no value, and every
split drops it. A datatype without constructors splits into no branches.
The module proves:

- `cover-sound`: when the checker succeeds, every list of closed values of
  the column types matches some row. A literal value always reaches the
  fallback, so its branch needs no case on whether the literal is named.
- `cleans-matches`: a matching row contains no absurd pattern. The clause
  that runs therefore always has a body, and an absurd clause is never
  chosen.
- `MixedExamples` evaluates four matrices. `f` above is covered, and is
  refused without its fallback row. `g` is covered because the empty type
  splits into no branches. An absurd pattern at a `Bool` column is
  refused.

The model always splits the first column, runs on fuel, and omits indices.
So it accepts an absurd pattern only at a datatype without constructors,
not at one whose constructors unification rules out. It does not check
that an absurd pattern stands at an empty type; such a row is only
dropped, which keeps coverage sound. This is a specification proof about
the model, not a refinement proof of `clauses.ml`.
