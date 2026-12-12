# Recognize permanently neutral tails in list-to-string conversion

At `d895efd9`, `Text.Pretty.Core` stopped at line 154. The call to
`String.length-replicate` left an implicit character open. After one
step the character list was `?c ∷ replicate n ?c`, with `n` a variable.
The converter reported a dependency on `?c`. Even after choosing the
character, the tail still prevents conversion to a literal string.

When the first unknown character waits for a metavariable, inspect
the already evaluated list spine for a variable or a permanently stuck
tail. Report that rigid blocker so ordinary comparison can check both
applications and infer their matching arguments. Keep the original
character blocker for a finite list, a tail meta, or a function still
waiting for its clauses. This requires no speculative assignments.
The scan is tail recursive, charges a step for each additional cons
cell, and forces neither its heads nor its tail.

Agda 2.8.0 in safe mode and agx agree on one and two successors and a
direct list variable. Both reject a wrong character, a wrong result
length and a zero-length case that leaves the character unconstrained.
The evaluator tests cover the distinct blockers, resumption after
assignment and step exhaustion. Both pinned roots now check, with 153
definitions in `Text.Pretty.Core` and 70 in `Text.Pretty`.

See the [paired measurements](../bench/history/2026_12_13_rigid_string_tails/README.md).
