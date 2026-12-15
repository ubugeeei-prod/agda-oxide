# Literal branch reads stay inside the table

`Eval.literal_branch` binary-searches the sorted literal cases of a case
tree and reads `cases` with `Iarray.unsafe_get` at
`lower + (upper - lower) / 2`, then recurses on `[lower, middle)` or
`[middle + 1, upper)`. An unchecked read outside the table would be
memory-unsafe, so every probe must lie in the range the search started
with.

[`eval.agda`](../../agda-oxide/semantics/core/eval/eval.agda) takes the
comparison with each key as an input and, with `/` from Agda's builtin
`div-helper`, proves:

- `middle-inside`: the native midpoint of a non-empty range lies inside
  it.
- `probes-inside`: every index the search reads lies in `[lower, upper)`,
  so a search over `[0, length cases)` never reads outside the table.

That OCaml's `-` and `/` agree with the natural-number operations follows
from `0 <= lower < upper`, which the model assumes. Literal comparison,
the work charge, and which branch is returned are not modelled, so this
does not prove that the search finds a present literal. This is a
specification proof about the model, not a refinement proof of
`eval.ml`. No new executable test was added; the existing literal case
tests exercise this path.
