# Keep independent arguments when one eta field is refined

The [closed solution](2547_refined_instance_context.md) recovered the
length instance, but other goals at the same split need ordinary
arguments and the remaining projections. Construct a sparse inverse
for one refined record among distinct bare arguments. Map each direct
projection to its declared field and omit the single field determined
by the rigidly blocked call. Never map the whole receiver. Reject a
receiver supplied separately, irrelevant fields and projection mismatches.

The rename suite now checks both recovery of the surviving projection
and escape failures for the computed projection and the receiver.
The rename, unify, clauses, abstraction, declarations, metas and elab
suites passed. Mint Soundness Properties Substitutions checks all 542
definitions. The aggregate Mint import still fails in Box at line 75.

The control used less CPU and resident memory in this sample. The
projection checks have the existing field limit. The separate cost
of retrying a non-pattern argument remains unmeasured.

See the [control measurements](../bench/history/2026_12_18_refined_record_inverse/README.md).
