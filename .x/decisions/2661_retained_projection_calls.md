# Preserve calls through projection dispatch

The application collector enters an ordinary function's case tree
directly in unique mode. It retains eligible calls around their values
for conversion and [projected indices](2658_projected_record_indices.md).
Projection mode must first consult its case plan. The fallback from the
collector called the definition reducer directly, skipping call retention
both on a plan hit and on a miss.

Pass function applications that reach this fallback through the global
application entry point. This preserves the same arguments, reduction
plan, eligibility checks and original call as a standalone application.
Other definitions still go straight to the reducer. Keep call inversion
disabled in unique mode.

The [case projection test](../../agda-oxide/semantics/core/eval/eval_projection_test.ml)
checks both the bare result and the retained record call, including the
order of both arguments and the projection hit count. The [package
comparison](../bench/history/2026_12_19_projection_calls/README.md)
replays a resource failure with the original checking budget. It remains
open how much of the extra work a single discarded call can cause in
conversion of large proof terms.
