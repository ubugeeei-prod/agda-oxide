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

The [model](../../agda-oxide/semantics/core/unify/unify.agda) assumes
reflexivity and a valid equality witness. It proves that delaying
a proof preserves the answer under those assumptions. The native
tests exercise the schedule, reset, isolation, exhaustion and a
mismatch in the ordinary path. The [measurements](../bench/history/2026_12_15_inspection_costs/README.md)
include the original LogRel control. Can the lambda table keep
expensive successes available while releasing more captured data?

This belongs to the common evaluator. Sampling decides which
existing proof to try. It introduces no compiled version and no
new source of evidence for conversion.

## Bound retention by competing admissions

Keep four entries in each of 32 buckets. A completed read costing
at least 262,144 steps can keep the first slot for up to 64 cheaper
insertions in that bucket. A tie or a more expensive read displaces
it. Hits do not renew its budget. Once it leaves the first slot it
can survive at most three more insertions. Replacing the option
wrapper with `or_null` pays for the cost and hold counters. Never
grow the number of retained closures or extend the inspection.

Only replacement changes. Preserve the ordered pair guard, depth
comparison, successful return requirement and monotone replay flag.
The Bucket argument in the model assumes a fixed inspection state
and a valid witness per entry. The native tests force eviction, ties,
and cheaper replacements. The [survey](../bench/history/2026_12_15_inspection_costs/README.md#retention-survey)
finds that most of the graph is also reachable through other roots.
A fixed slot count cannot bound the size of one captured value.
Can a specialized comparison avoid building the large spine without
retaining the enclosing environment?

## Fuse a projected family only on observed inputs

In the last inspection of the Woset interval, right closures with
different slot offsets often construct the same head, rigid prefix
and projection. The embedded relation can still change. Specialize
the sequence in [EvalJIT](../../agda-oxide/jit/eval/README.md#fuse-a-projected-family-opening-with-conversion)
after eight matching single-step observations in at most 32 eligible
calls. A fixed window and one immutable version bound work and storage
even if new families keep appearing. No new entry refers to a binder,
body, environment or result. This work concerns conversion during
checking. RuntimeJIT has no role in it.

The observed levels and head select a version. Each use must establish
the current right opening, left prefix and projected relation again.
If the left opening fails, propagate the error. If the comparison
guard fails, rebuild the deferred right spine with the actual relation
and continue once. The ordinary path owns exhaustion. The
[model](../../agda-oxide/jit/eval/projected_family.agda) assumes a
stable inspection, one available depth slot and the kernel's live
conversion rule. It proves preservation for the modeled exits. It
does not verify extraction of the guards from OxCaml.

Keep the driver opt-in under TrustedEval as in section 14.7 of
the dependent JIT language specification v0.1. The [audit and
measurements](../bench/history/2026_12_15_projected_family/README.md)
show fewer allocations. The instruction benefit in isolation vanishes
when transport already skips most of the same calls. Peak resident
memory can increase. Can the driver identify the remaining profitable
sequences before paying to dispatch them?
