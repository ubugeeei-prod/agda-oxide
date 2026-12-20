# 3064. Defer checked first projections in dependent indices

The type of a second projection can mention the first projection of
an expensive proof. Keep the complete application and its checked arguments
until the index is demanded. Restrict this to completed, unsealed calls
and the checked first-field shape. Recheck the shape and arity during
renaming, and rename every operand. During termination analysis, avoid
expansion only when the bounded scan proves the entire call independent
of the current group. Keep ordinary expansion for possible recursion.

Do the remaining C-Spaces examples demand the same proof computations? See the
[measurements](../bench/history/2026_12_21_dependent_projections/README.md).
