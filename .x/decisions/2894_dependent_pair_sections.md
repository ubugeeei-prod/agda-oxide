# 2894. Delay pair sections until the field family is known

The [indexed constructor change](2820_matrix_sections.md) made all
unambiguous trailing constructor sections eager. Checking the vector
predicate directly in Cubical Mini passed at `ac2c8d7c2` and failed
at its child `21dece50b`. The branch `(fzero ,_)` can constrain
the function passed to the decision procedure before its other
branch supplies the family. The local helper then reached its first
pattern while its whole signature was still a metavariable.

Keep the section delay for eta record constructors with an open
argument domain. Let the expected type select the second field's
family and recheck the original section. Continue to infer an indexed
datatype constructor immediately. The small native case checks both
a valid decision procedure and the field type in the diagnostic for
a wrong tag. The package regression exercises the original failure.

Do non-eta record constructors require the same scheduling? See the
[measurements](../bench/history/2026_12_20_cubical_mini_pair_sections/README.md).
