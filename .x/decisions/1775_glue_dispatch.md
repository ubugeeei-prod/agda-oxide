# Route Glue openings through the projected relation check

The [first trial](1583_glue_openings.md) dispatched over three
million times to specialize 20,638 left openings. Waiting for a
primitive comparison would miss the work because both arguments
have already been opened. Instead, let the experimental driver use
the variable-head arm of the existing projected relation match.
[The predicate](../../agda-oxide/jit/eval/glue_opening.mli) inspects
only syntax. Keep projection checking in the kernel. The borrowed
callback variant added 0.193% instructions even with the handler
disabled. The predicate and the caller's classifier both pass
the zero-allocation check.

After earlier rules, warmup and completed comparisons, reserve the
usual residual ticket on every surviving visit. Count negative
guards too. Only an observed plan may try opening the right side.
Check the live primitive definitions, rigid point and repeated level
slot before charging. Use a bounded non-forcing read of the level.
Build the retained spines directly, make fresh closures and evaluate
the base in the current environment. If a guard fails, instantiate
only the missing side. Preserve the right result when the left fails.
Leave the left bound searches, path body and conversion live. Revisit
the savings when the ordinary evaluator can suspend these operands.

In the [Woset experiment](../bench/history/2026_12_15_glue_dispatch/README.md)
27,866 dispatches captured all previous left hits and 26,139 right
openings. The unchanged local policy kept one version and dropped
none, giving no credit for right-only hits. The Agda model checks
spine order and accounting. Differential replay under TrustedEval
checked both openings separately. This follows the distinction in
section 14.7 of the dependent JIT language specification v0.1.

Keep the driver experimental. Charging for the whole run as in
section 22.4, we saved 17,868,672 allocated bytes on the fixed
prefix with the split evaluator. Instruction ranges overlapped.
The full Simulation attempt still exhausted its step budget.
Neither RuntimeJIT nor the installed checker needs this dispatch.

Can we specialize the remaining path body and its consumer across
the 1,766 expensive left hits while preserving variable bound costs?
Which completed workloads reach this branch often enough to pay
for the extra match?
