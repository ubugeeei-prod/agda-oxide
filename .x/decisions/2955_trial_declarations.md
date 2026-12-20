# 2955. Stage a direct signature until catchTC commits

Cubical Mini's copattern generator tries to declare its target and
recovers when the target already has a signature. A new global cannot
be rolled back by the solution trail. For a direct `declareDef` in the
first branch of an outer catch, check the signature inside the trial
and publish it only after the trial fits. A discarded trial leaves the
name reserved. No continuation can observe the new signature before
settlement. Keep nested and speculative declarations, instance
registration and postulates outside this path.

The test exercises both existing and fresh names, recovery from a bad
signature, a missing declaration and a wrong proof. Lint and 791 native
cases passed. This addresses one step in `Meta.Copattern`. How should
a generated copattern clause preserve the syntax of a reduced field? See the
[measurements](../bench/history/2026_12_21_trial_declarations/README.md).
