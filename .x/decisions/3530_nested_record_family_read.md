# Stop at an unknown family before splitting a local record

A local clause can match a constructor inside a pair before the use of
the helper has determined the second field's type. The scheduling
decision needs only the presence of an open metavariable. Materializing
the entire normalized record first can expand large unrelated indices,
as in the nested clauses of `Ordinals/Exponentiation/Taboos.lagda`.

Use the existing solution query for the same readback predicate. It
stops at the first match, ignores kept generalizable variables and
falls back to quotation during operand capture or rewriting. The split
still has to be checked after the enclosing use.

In the regression the last argument of the pair type is unknown and
an earlier argument contains a tree under lambdas. The least successful
reference budget fell from 2,352 to 549 steps. At 1,000 steps all four
modes previously ran out of fuel and now check ten definitions. A wrong
selected branch fails the final equality proof. At 100 steps the
resource diagnostic survives.

A later split may have an expensive family before any open variable.
Can its universe arguments decide the same question earlier? No
change to the pinned counts.

See the [control measurements](../bench/history/2026_12_22_nested_record_family_read/README.md).
