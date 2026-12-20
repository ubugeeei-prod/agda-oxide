# 3000. Infer the instance domain of a composed map

In a dependent composition the left operand takes a hidden input
and the right operand takes that same input explicitly. The right
operand can fix the domain of a lambda passed to the first map.
Use the existing shared flexible input check for partial maps under
a hidden binder. Also recognize a parenthesized lambda applying its
own argument with a hidden instance before a second named operand.
Check every operand against its ordinary domain after ordering.

The negative cases preserve the type error and reject a wrong name.
Can the latter diagnostic identify the mismatched name directly? See the
[measurements](../bench/history/2026_12_21_map_instance_domain/README.md).
