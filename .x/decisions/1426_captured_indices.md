# Match a constructor field identified with a captured index

In [Substitution](https://github.com/graded-type-theory/graded-type-theory/blob/fbe73619ae020bee2ca5caabf97903d1eef5df7d/Definition/Typed/Decidable/Internal/Substitution.agda#L1171)
an extended lambda splits the hidden kind of a level constructor. The
index equation identifies that field with a variable in the captured
context. Checking just the resulting slot loses the pattern's origin.

Pass the source slot of a constructor pattern to the split. For a
captured variable require a local, relevant and unerased field that
aliases that very variable. Keep the captured slot in the case tree
and refresh its dependents when entering a branch. Keep the ordinary
checks on the discriminant, index equations, coverage and branch types.
Literal and forced patterns retain their former behavior.

The [tests](../../agda-oxide/semantics/elab/clauses/clauses_test.ml) check the
computed branch, an incorrect result, an ill-typed clause and missing
coverage. See the [comparison](../bench/history/2026_12_15_captured_indices/README.md).
