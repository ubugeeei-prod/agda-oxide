# Specialize the argument spine of a left Glue opening

A lambda inspection on Woset often opens to `primGlue` on both sides.
Even for the same left code, environment, binder level and erasure in
one inspection, the nearest previous opening charged a different cost
in 589 of 10,089 matches. All 589 differences equalled the difference
in `variable_bound` steps. This [survey](../bench/history/2026_12_15_glue_openings/README.md)
covers a single retry. Replaying a result or a fixed charge would
require evidence about the live scope that this key cannot provide.

Use [`Glue_opening`](../../agda-oxide/jit/eval/glue_opening.mli) to
specialize the stable part. An observed pair gives the driver a reason
to try the rule. Validate the left syntax, primitive definitions, case
tree, both solved projection bodies and the current scope before any
charge. The plan owns no observed value. Construct the fresh binding
list directly and read the three surplus arguments from this invocation.
Leave bound searches, the path body, its application and the conversion
live, including the ordinary resource exits. The [model](../../agda-oxide/jit/eval/glue_opening.agda)
proves selection for an abstract continuation. The executable evidence
is differential testing under TrustedEval, as in section 14.7 of the
dependent JIT language specification v0.1.

The shared evaluator owns the stuck path continuation and a non-forcing
operand query. The ordinary collector currently visits the entire prefix.
Until a new demand contract justifies skipping any suspended cell, decline
before the first charge when readiness is unknown. Price the saving again
when the ordinary collector changes. Keep this inside checker evaluation.
RuntimeJIT handles execution of checked programs.

Leave the broad driver hook disabled. The isolated 12-slot fixture
spent 17.10% fewer instructions with 1,024 calls per plan and 23.05%
more with one. Across the fixed Woset prefix the earlier rules left
only 20,638 hits in 3,211,405 dispatches. All hits agreed with ordinary
replay. The existing residual price withholds the hook and the local
trial kept no version. Section 22.4 motivates charging the whole
experiment. Keep the admission rules and history unchanged.

Can an existing path dispatch expose the candidate without visiting
unrelated comparisons? Does the ordinary path still need the complete
binding list when the live leaf reads only a few slots?
