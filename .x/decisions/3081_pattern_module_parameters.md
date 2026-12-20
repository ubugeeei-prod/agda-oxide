# 3081. Infer module levels before a trailing parameter pattern

The final record pattern used to disable inference for every earlier
module parameter. When its type needs no generalizable variable of
its own, infer the typed named prefix first. Bind the pattern and
check its projections in the resulting module context. Retain direct
binding for a mixed prefix or further generalization in the pattern.

Can a later pattern constrain a level from an earlier binder? See the
[measurements](../bench/history/2026_12_21_pattern_module_parameters/README.md).
