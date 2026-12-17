# Decline neutral pruning before quoting a constructor argument's solution

While checking ⨂assocIso-ret in Cubical.Algebra.AbGroup.TensorProduct,
the equation for an unsolved application tried to prune an argument
headed by the tensor sum constructor. Reading back the proposed solution
exhausted the remaining 30 million steps before checking whether this
argument was eligible.

Without active rewriting, forcing a constructor leaves a constructor.
The neutral argument collector stops at that first argument regardless
of the variables in the proposed solution. Extend the existing projection
guard at the outer end of the spine. Do not look through other eliminations,
force suspended arguments, or skip the observation under operand capture.
The caller still checks for a pruning image and postpones the equation when
necessary. No assignment or conversion is accepted by this guard.

A tower of 64 successors reproduced the unnecessary depth failure with
a bound of 16. The same call now leaves the original metavariable open
without creating a replacement. An active constructor rewrite can still
expose a neutral and permit pruning. The existing 49 declarations of the
metavariable specification check in Agda 2.8.0 and all four Ag2O modes.
They do not prove the implementation's resource bound.

[Control measurements](../bench/history/2026_12_17_constructor_pruning/README.md)
include both slower and faster samples. TensorProduct still reaches the
step limit later in obligation settlement and is not counted.
