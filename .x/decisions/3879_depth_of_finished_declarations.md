# Forget the depth of finished declarations

## Context

`MetricSpaces/DedekindReals` of TypeTopology checks alone in 6 seconds, but the
project's `index` ran out of its 100 million steps in it. The outcome depended on which
modules had been checked before.

A saved result records how much stack its computation needed. A read may reuse the
result only if that much stack is still free, so that reuse and recomputation reach the
depth limit alike. The running record of the deepest frame, `depth_bound`, belongs to
the evaluation scope and only ever grew:

1. A result saved in a later declaration took its need from the record, which still held
   the peak of all earlier declarations.
2. Reusing that result at depth *d* raised the record by *d*.
3. The next result was saved with the higher need.

After the modules that `index` loads before `Groups.Type`, the record stood at 19,744,
which is the limit of 20,000 less the reserve of 256 frames. A result saved with that
need can no longer be reused from a frame deeper than the one that saved it. Only
comparisons that measure their own peak (`with_record_lines`) still shared such results.

## Decision

`Term.release_instances`, which runs between declarations, sets `depth_bound` back to its
initial 255 when no evaluation is in progress (`depth = 0`).

No bound becomes too small. A result saved earlier keeps its own need. A result saved
later covers every frame entered or reused since the reset, and those are the only frames
its computation can contain. When an evaluation is in progress, the record stays.

The reset also makes the steps of a declaration depend less on the modules before it.

## Evidence

- `term_state_test.ml` checks that the record is kept at depth 256 and reset at depth 0.
- `eval_retained_test.ml` reuses a result at depth 100 in 64 declarations. Without the
  reset, the sixth reuse fails.
- `DeclarationDepth` in `eval_limits.agda` proves for a list of peaks that the record
  covers each peak after the reset (`covers`) and never exceeds the record that would
  also carry earlier peaks (`forgets`). It specifies the arithmetic, not the OCaml code.
- [Measurements and regressions](../bench/history/2026_12_28_depth_of_finished_declarations/README.md).

## Open questions

- Costs still vary a little with the load order, because the call tables pick a slot by
  the number of a definition. Equation 2,252 of `MetricSpaces/DedekindReals` takes
  between 38,348 and 40,406 steps.
