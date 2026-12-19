# Determine named continuations before final pattern clauses

Calf's merge bound passes a continuation as a named hidden argument
to `bound/bind/const`. The two costs and the first bound intervene
before the proof by cases. Checking the entire application in source
order left the continuation's negative branch unknown. The nested
proof then had to infer a recursive equality argument before the outer
comparison had supplied the branch that determines it.

For a leading named hidden operand followed by intervening arguments
and a final clause lambda, apply the prefix with the usual insertion
rules. Plan the last argument against the resulting telescope. Only an
independent proof can wait for the result comparison. Charge the scan
of the argument list and copy the prefix only on a match.

Agda 2.8.0 and the [small examples](../../agda-oxide/semantics/elab/expressions/heads_pattern_arguments_test.ml)
agree on the inferred indices, a conflicting index and a missing case.
The example needs no rewrite rules. The [package comparison](../bench/history/2026_12_19_calf_merge/README.md)
also exercises rewriting. A separate constraint in the parent sort's
congruence proof at 111:5 remains open.
