# Specialize projection inputs inside path evaluation

Follow the producer and consumer from [Glue dispatch](2182_glue_dispatch.md).
Selecting the first component never licensed us to omit the second.
All 15,471 fused second components on the long Simulation prefix
crossed an observation boundary. The witness application did so
15,563 times. Preserve those calls and their charges.

Use [`Projection_inputs`](../../agda-oxide/jit/eval/projection_inputs.mli)
in the opt-in EvalJIT library. Start at a direct field call whose checked
tree consumes only its record. The extra information available at runtime
is what the four solved parameter metas do on the actual variable slices.
Discard pure unused results. Run supported live applications and
projections on the caller's cells without first copying a prefix.
Retain evaluation order, the depth checks before live work and the
projection's tick. Replay no result or fuel estimate.

The last parameter's meta indexes a bounded table per inspection. At 100M
this reduced preparation from 144,912 to 7,193 plans compared with indexing
the same table by projection. Check the exact source, live field entry,
four solution bodies and slot readiness on every hit. No closure environment
is retained. Failed guards run the ordinary collector with the record
already in hand. Exceptions from a started operation propagate.

In the [controlled experiment](../bench/history/2026_12_16_projection_inputs/README.md)
the 600M prefix used 2.20% fewer instructions and 2.98% fewer allocated
bytes with the rule enabled in the same binary. The 12,329,472 hits
avoided 149,329,746 binding cells in addition to the argument lists.
The prefix still exhausted its step budget. The completed controls
include small regressions and a poor ratio of hits to preparation on
Nat. Keep the hook in the private driver. There is no change to
RuntimeJIT, the installed evaluator or the earlier admission policy.

The updated checker showed a repeatable 24.48% peak RSS increase on
Hexagon with unrestricted recording. Restrict the experimental driver
to inspections where the earlier Glue dispatch has already prepared
a projected path. Reuse its live plan as a selection signal only.
This kept 96.24% of Simulation hits at 100M, removed all field history
on Nat and brought Hexagon's peak back within 0.1% of the disabled
median. The cause of the original peak has not been isolated.

This trial uses TrustedEval under sections 14.5–14.7 and 22.4 of the
dependent JIT language specification v0.1. The
[schedule proof](../../agda-oxide/jit/eval/projection_inputs.agda)
assumes correct input classification. Native tests and sampled replay
exercise the implementation separately.

Can workloads without Glue offer equally cheap evidence of repeated
projection work? Measure the cost of any new selector on short scopes
and compare retained memory as well as total allocation.
