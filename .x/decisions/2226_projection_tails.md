# Select the record before binding the point

Extend [the two recent projection slots](2215_projection_guards.md)
to the lambda body that supplies a path application as its receiver.
Keep the existing Glue trigger and admission history. Activate only
after finding an already prepared field plan in a recent slot.
This is an opt-in TrustedEval experiment. The installed evaluator
and RuntimeJIT do not call it.

On the [fixed 600M prefix](../bench/history/2026_12_16_projection_tails/README.md)
7,228,723 revisits to adjacent calls shared seven of eight bindings.
The new point belongs to the missing first cell. Remembering the tail
itself gave less than 0.2% fewer instructions at 100M. Weak references
added allocations. Strong references could keep an unbounded graph
alive. Instead inspect the caller's existing tail and leave the point
unbound until the ordinary fallback needs it.

Before evaluating anything, guard the current projection and solution
bodies, the two variable closures and captures, the interior point,
both primitives and the selector tree. Distinct singleton levels can
share one bare rigid atom. Their maximum would construct a value
without spending fuel. A four-bind selector returning variable one
projects the newest of its three saved arguments. Preserve the path
tick, selector entry and tick, input frames, field entry, tick and
ordinary projection. A failure after commitment propagates. A miss
resumes before binding the point with the enclosing frame still live.
The guard costs O(width + capture distances), each bounded by 32.
No new table or reference to an operand outlives this call.

In the standalone trial 7,155,586 of 12,028,003 field hits moved
earlier. The fixed long prefix used 1.21% fewer instructions and
allocated 3,892,639,280 fewer bytes. The updated checker used 1.45%
fewer instructions and allocated 2.44% less in a same-binary pair.
Both runs stopped at the step limit. The completed controls had no
early hits and used 0.075–0.152% more instructions in separate builds.
Keep the driver private. Can an existing caller select the specialized
entry once for a whole scope without adding work to unrelated lambdas?

The dependent JIT language specification v0.1, sections 14.5–14.7 and
22.4, informs the guard, fallback and measurement boundaries.
The [model](../../agda-oxide/jit/eval/projection_inputs.agda) proves
the schedule under the guard assumptions. [Native tests](../../agda-oxide/jit/eval/projection_inputs_test.ml)
exercise the actual guards and resource exits. Sampled ordinary
replays check the trial on Cubical inputs. These cover different
parts of the contract.
