# Reuse the quoted body after a projected Glue opening

Keep two independently selectable [EvalJIT operations](../../agda-oxide/jit/eval/README.md#apply-a-partial-path-to-the-current-point)
in the checking evaluator experiment. Start from the
[paired openings](1775_glue_dispatch.md). Preserve the existing
residual policy and take no additional credit for either operation.
Keep the installed checker and RuntimeJIT unchanged.

The live path and its consumer can teach an inspection two partial
function targets. Sharing them across opening replacements handles
1,735 of the 1,766 expensive openings in Woset Simulation. The rule
still evaluates both fields and pays for variable bound searches.
Eliminating the intermediate pair helps allocation, but this is a
small part of the work. Reconsider the rule if the ordinary evaluator
can suspend the fields.

Prioritize the readback that follows conversion of the Glue prefix.
The observed branch depends on the point and four other captures.
Keep four small syntax bodies with weak input guards for one read-only
inspection. A collected input causes a miss. Require an effect-free
observation, stable state and sufficient depth and fuel. Instantiate
the residual body in the current endpoint environment and compare in
the original mode. On a failed branch selection resume at ordinary
restriction so a future suspended operand is read only once.

In [the trial](../bench/history/2026_12_15_glue_path/README.md)
72,220 hits replaced 884,695 steps of quotation with equivalent fuel
charges. Over the fixed prefix the readback-only version reduced
median process instructions by 1.10% and allocated 424,848,328 fewer
bytes. The application version alone saved 3,619,824 bytes and its
instruction delta changed sign across builds. The longer attempts
still exhausted their step budgets. Three completed roots had no
visits to the rule.

This follows sections 14.7 and 22.4 of the dependent JIT language
specification v0.1. The safe model assumes clean, valid observations.
Replay checks the experimental TrustedEval implementation on the
measured inputs. Neither supplies a certificate for an arbitrary
quoted body. Keep charging the original steps and include setup,
retention and misses in process measurements.

How much of the remaining 1,395,216 steps through forcing the expensive
paths depends on fresh bound searches? Can we reuse a bound under a
smaller guard than the operand graph itself? Which completed checks
reach this conversion often enough to justify deployment?
