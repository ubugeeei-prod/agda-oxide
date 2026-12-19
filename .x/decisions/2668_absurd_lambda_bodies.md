# Check absurd lambdas inside extended lambda bodies

The warning scan visited patterns of an extended lambda but skipped
the corresponding bodies. In Cubical Mini the expression returning a
negative decision uses an absurd lambda in such a body. Its parentheses
cannot be a clause pattern requiring an absent right-hand side.

Visit each present body with the existing right-hand-side traversal.
Keep the pattern traversal separate. The type checker still checks
that the domain of an absurd lambda is empty.

Agda 2.8.0 and the release checker accept a branch returning an absurd
lambda through an application. Both stop on an absurd clause pattern
followed by a body under -Werror. The tests also reject an inhabited
domain. The Cubical Mini reflection import advances past the warning
at Data.Reflection.Instances.Discrete line 46 and then fails instance
search in Data.List.Path at 135:35. It adds no coverage yet.
