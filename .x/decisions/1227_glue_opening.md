# Open shared Glue branches at the demanded endpoints

The [previous trace](1214_path_line_demand.md) found 79,245 equivalence
closures in a Woset guard. Adjacent closures shared syntax and had
distinct captures. Each readback visited 158 nodes. The two demands
on the equivalence line are at zero and one. Apply the endpoint rules
in the [common evaluator](1021_common_evaluation.md). They follow from
the checked family and registered primitives in every evaluation mode.

## Preserve the current environment

Keep the extent, endpoint and forward projection checks for
[Glue transport](0678_glue_transport.md). Require an equivalence lambda
projecting the registered second field of an applied capture. The capture
must be a saturated partial union on `(~ i)` and `i` with the same fresh
rigid coordinate. Check both primitive identities, visibility and the
endpoint kit. Both branches must be lambdas sharing their environment
by identity, with the fresh coordinate first.

The [transport bound](0984_operand_bounds.md) already covers every live
capture of the original family. Look through at most one plain forwarding
lambda. Check up to eight remaining environment cells against earlier
bare levels, closed global heads or the first sixteen live-mask positions
of the source environment. Accept a captured value or either field of a
captured pair by identity. The existing conservative mask covers all
captures when syntax analysis runs out of budget. A missed guard leaves
ordinary readback available.

Replace the first cell with zero for the left branch. Supply the canonical
erased proof used by partial union and project the equivalence. Apply its
forward map, move the image along the base, then open the right branch at
one for the fibre centre. Charge both selections. No part of this operation
retains the environment for a subsequent transport.

[GlueEndpoints](../../agda-oxide/semantics/core/eval/eval.agda) establishes the
two selections assuming the branch reads only covered levels and the
environment agrees below the fresh level. It leaves the correspondence
of those premises with the implementation open. [Evaluator cases](../../agda-oxide/semantics/core/eval/eval_test.ml)
exercise both coordinates in the same result, all four modes, visibility,
capture bounds, fallback and exhaustion.

## Admit shorter completed comparisons

After this change a cheaper lambda comparison can miss the 2,048-step
threshold for [inspection reuse](1057_lambda_inspection.md). With that
threshold we saw 93,582 transports at the same guard. Lowering it to
256 brought the count to 78,093. Keep the delayed first probe, backoff,
32 buckets of four entries, full capture checks and read-only lifetime.
Only completed comparisons can enter the table. The [solver regression](../../agda-oxide/semantics/core/unify/unify_test.ml)
fits the repeated height-eight comparison into 5,400 steps and rejects a
different capture. The old admission threshold exhausts that budget.

[Measurements](../bench/history/2026_12_14_glue_opening/README.md) show
10.1% fewer steps and 17.0% less allocation at the later Woset assignment.
Six completed inputs cost 532 additional steps in total. The entire Woset
file still reaches the step limit. Which branch shapes and captures account
for the 8,677 remaining equivalence readbacks at the first guard?
