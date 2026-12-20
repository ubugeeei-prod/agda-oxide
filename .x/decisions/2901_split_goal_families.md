# 2901. Recover restricted goals after a constructor split

A direct macro call in the empty list case of List-lex-set-prop
needs to see the excluded family is-prop. The original signature
cannot simply drop the clause telescope after a parameter became
a constructor. Evaluating the goal loses the family head.

When the direct slots are in order and there is no flexible prefix,
reuse the existing rigid clause substitution if the signature cannot
be read directly. Require the same binder visibility, initial goal,
context and conversion check. Leave uncertain operands withheld.
The macro regression inspects the actual Boolean constructor under
the excluded family. Both Agda 2.8.0 with double checking and the
checker accept false and fail the deliberately wrong true pattern.

How can a projected field recover the same syntax when splitting
its argument also introduces new variables? See the
[measurements](../bench/history/2026_12_20_split_goal_families/README.md).
