# Keep record patterns in disjoint projection branches

A function can return a whole value at zero and give its fields
at a successor. When one field destructures a pair and another
uses the entire pair, the two projections must still belong to
the same successor branch.

Allow the existing eta record suffix rule when every whole clause
is separated by an outer constructor. Check earlier clauses too.
Keep the original patterns in the field clauses, with the usual
coverage and body checks. A reduced example agreed with Agda
2.8.0 under double checking. The focused suites also reject a
missing field and an ill-typed body.

The pinned finite sequence quotient proof progressed from line 123
to line 168. How should the nested projections agree on positional
implicit binders omitted by some clauses?

See the [control measurements](../bench/history/2026_12_21_disjoint_record_arguments/README.md).
