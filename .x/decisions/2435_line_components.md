# Share completed subtree bounds after a solve in unique inference

## Decision

The [Glue comparison trace](2431_glue_readback.md) found two large
walks between argument images. Opening a record line needs a bound
on free levels to choose a fresh point. Closing a component only
needs to know whether all its live levels fall below that point.

Keep the [transport scope](1387_line_bounds.md) through both operations
when a solve has disabled the enclosing table. Under unique inference
wait for the existing 4,096-step warmup inside a comparison. Borrow
the same lazy storage used for [lossy lines](2262_lossy_line_bounds.md).
Use the original rules for marked calls, operand capture and rewriting.
Do not enable reuse of opened lines.

The two solution stamps answer different questions. The comparison's
entry count determines when to keep the [early exit](2415_component_bounds.md).
The table's entry count determines whether the current operation can
share a bound. Stop on the first excessive live level or completed
bound. Charge one visit and enter the current depth even on a hit.
A rejected parent publishes nothing. Its completed children can
still help a later exact query. A further solve disables the table.
Restore the outer table on return and on exceptions, including
resource failures. Nested trials may return to the same count with
different assignments in successive scopes.

Keep the existing 256-visit delay, 256 slots in unique inference and
[four-way replacement](2160_bound_queues.md). Compare by identity.
For a completed subtree costing n visits, k further queries cost k
visits while the entry remains resident and valid. Eviction and
a change of solutions can force a new walk. The slot bound limits
references, not the size of their graphs.

Current inputs and local state suffice. No history, admission change
or generated operation is needed. Leave EvalJIT and RuntimeJIT alone,
following the owner's *Dependent JIT Language Specification v0.1*,
sections 9.4, 14.7 and 22.4.

## Evidence

The [identity census and matched runs](../bench/history/2026_12_18_line_components/README.md)
find only 36 cross-kind root matches among 38,286 component checks
in the expensive window. Completed subtree visits within a transport
overlap 124 million steps of those checks. The measured gap drops
from 279,485,213 to 16,720,070 steps. Using only a fresh table loses
short exits in another window. Stretching the table to a whole lambda
comparison saves some more steps but extends lifetimes without an
instruction reduction in this trial.

At image 1,108 the retained build spends 26.08% fewer module steps
and 13.21% fewer process instructions. Allocation is almost unchanged
and peak RSS rises 0.91%. At a fixed 900 million steps more work
fits and peak RSS rises 11.15%. One of five completed controls spends
0.28% more instructions. Woset Simulation remains incomplete.

[TransportScope.fits-saved](../../agda-oxide/semantics/core/eval/eval_limits.agda)
proves substitution of an exact prefix bound for the same sequence
of live contributions. The [tests](../../agda-oxide/semantics/core/unify/unify_line_bounds_test.ml)
exercise the implementation's table lifetime, solution changes,
partial walks, hit accounting and guards. The proof assumes correct
live slots and a completed bound. It does not establish these facts
for the native evaluator.

## Open question

In the longer run, 112 of 192 samples outside the Glue image hook
still stop in the free-level walker. How much of that is the first
visit to a small, fresh term, a table hit, or the descent through
a repeated capture before the table activates?
