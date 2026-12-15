# Budget optional comparisons inside an inspection

During [Woset conversion](1441_conversion_retries.md), checking
whether stuck spines already agree usually consumes work and then
falls through to ordinary comparison. Keep the [shortcut for
mutual definitions](1442_logrel_symmetry.md). Use a local delay
only inside a single read-only inspection.

After a miss costing c steps, skip the next c candidates. Double
the multiplier on consecutive charged misses up to 32, limit the
delay to 255 candidates and restore full sampling on a hit. Zero
cost rejections do not increase the delay. The graph check itself
is limited to 64 steps. The inspection owns two immediate counters.
A nested inspection or a new retry starts with no history. Read
and Solve keep testing every eligible candidate.

A delayed attempt takes the same polarity, nonvariant and argument
path as an ordinary miss. No new equality is inferred. Existing
guards against rewriting, operand capture and non-unique inference
remain in the graph check. Resource exceptions propagate. Fuel use
can change, so compare work to the same installation and check
completed inputs independently.

The [model](../../agda-oxide/semantics/core/unify.agda) assumes
reflexivity and a valid equality witness. It proves that delaying
a proof preserves the answer under those assumptions. The native
tests exercise the schedule, reset, isolation, exhaustion and a
mismatch in the ordinary path. The [measurements](../bench/history/2026_12_15_inspection_costs/README.md)
include the original LogRel control. Can the lambda table keep
expensive successes available while releasing more captured data?

This belongs to the common evaluator. Sampling decides which
existing proof to try. It introduces no compiled version and no
new source of evidence for conversion.
