# 3279. Infer earlier constructor parameters under a first projection

An equality pattern can determine the first projection of an eta
pair before the clause body determines a constructor parameter.
Preserve that parameter when the quoted replacement has a constructor
head and each hole takes only bare variables preceding the pair.
Limit the syntax walk to depth 128 and charge each visited node.

Keep the existing constructor type, dependency, quantity and final
obligation checks. A parameter with the pair in its spine still
blocks the split. Can later fields be handled without introducing
dependencies through the intervening telescope? See the
[measurements](../bench/history/2026_12_21_projected_constructor_parameters/README.md).
