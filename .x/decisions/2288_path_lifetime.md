# Price projection reuse after case selection

The [previous path rule](2279_path_observer.md) already replays
completed case bodies. A caller can still reverse the same blocked
spine, construct an argument list, enter a field helper and find
a previously completed case. Charging that whole sequence as a
new saving would count the case twice.

## Decision

In the private TrustedEval driver, leave the first opening of
each 128-opening period to case selection. Sample projections
during the second opening with those hints active. Use the
[case and projection filters](../../agda-oxide/jit/eval/path_calls.mli)
before building callbacks. The filters only decide whether to try.

Require a rigid blocker with 1–32 ready application cells and a
completed, positive-cost, effect-free observation. On a match, check
the identical record, field, projection, demand, owner, solution
state, evaluation guards and both budgets. A hit avoids walking
the spine again. Preserve enclosing vetoes and depth marks. Debit
the complete recorded cost once. The [model](../../agda-oxide/jit/eval/path_calls.agda)
shows that combining the two charges preserves the remainder and
failure for every budget. It assumes the driver's purity and peak
witnesses.

Estimate construction saved on a sample hit by the length of the
argument list. Debit three cons cells per installation for the nine
words in the saved entry. This is a selection heuristic. It does
not estimate transitive graph size or authorize a reduction. Cap
each signed balance at ±256, reset it on replacement and keep only
positive hints. Use 16 direct slots in addition to the 32 case
slots. Clear all values on return and on exception.

## Evidence and limits

In the [600M Simulation comparison](../bench/history/2026_12_16_path_lifetime/README.md),
986,756 projection hits displaced 622,924 case hits. The net increase
was 987,300 replayed ticks. Cumulative allocation fell by 841,235,320
bytes and retired instructions fell by 0.0383%. Peak RSS rose by
59,932,672 bytes. Broader interception increased allocation and
instructions. Forcing local callbacks reduced allocation further
but added instructions. Keep the early filters with ordinary callback
placement.

The [per-module budget](2284_per_module_step_budget.md) changes
the amount of work covered by the same limit. The updated 600M
audit agreed on all 3,256,763 hits. The single pair showed a
7.96% peak RSS regression. The sampled extra projection roots
released at most 532 words at return. A separate minor heap
experiment changed the preceding rule's RSS difference substantially.

Keep explicit activation in the experimental driver. Neither the
normal checker nor RuntimeJIT gained a new hook. How much memory
becomes unreachable during an opening, and when does the next
major collection recover it? The return samples cannot answer
that question.
