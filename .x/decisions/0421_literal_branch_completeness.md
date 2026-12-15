# Literal branch search finds every present literal

[0416](0416_literal_branch_reads.md) proved that `Eval.literal_branch`
reads only inside its table, but not that it finds anything. A binary
search that skipped a present literal would make a literal clause fall
through to the fallback branch, which is a wrong reduction rather than a
crash.

[`eval.agda`](../../agda-oxide/semantics/core/eval/eval.agda) models the
table keys as a function from index to ℕ, the comparison as the order on
ℕ, and the search with the same midpoint and recursion as the native
code. It proves:

- `search-sound`: a returned index holds the literal.
- `search-complete`: if the keys are monotone on `[lower, upper)` and the
  literal is the key at some index of that range, the search returns an
  index whose key is the literal, given fuel at least the range length.
- `table-complete`: the search over `[0, length)` with fuel `length`
  finds every present literal.

The native search has no fuel; the range shrinks on every step, and the
model's fuel bound is the range length. The model assumes that
`compare_literals` is a total order and that case trees store `cases`
sorted by it, and it represents literals by natural numbers. It does not
model how case trees are built, text or mixed literal kinds, or the work
charge. This is a specification proof about the model, not a refinement
proof of `eval.ml`.

The executable conformance test "should find every present natural
literal case at every table size" builds tables of 0 to 17 even
naturals, checks that each present literal selects its own branch, and
checks that each absent literal between and beyond them falls back.
