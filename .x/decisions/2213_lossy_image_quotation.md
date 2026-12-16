# Keep inference spines in ordinary Cubical quotation

Reject the [quotation experiment](../bench/history/2026_12_16_lossy_image_quotation/README.md).
It saves about 4.2 million evaluator steps before the coherence
square in `GroupPath`. Both versions still exhaust the default budget.
On the accepted prefix, the experiment increases instructions by
1.3% and maximum resident memory by 4.3%.

## Experiment

[Transport lines](1195_transport_readback.md) read the image of a
retained call. The same distinction matters for ordinary and face
quotation in a module using lossy inference. When quotation opens a
lambda, evaluating its body can build many new retained calls. Each
construction allocates a spine and charges the argument count and an
extra step. The two readers force each image before emitting syntax.

The experiment suppresses construction of discarded spines while
reading a Cubical image. It keeps the lossy reduction rules and the
original operands.
The outer reader owns the existing line flag and restores it on success
and exception. A nested read inherits it. No split observation or record
opening from this traversal can be reused outside it. Operand capture
and rewriting keep their ordinary behavior. In particular, signature
quotation still records the original head and arguments for later
inference, including an application of a previously retained call.

Native checks in all four modes cover fresh calls and applications of
captured calls, the remaining evaluation step, exact output, signature
readback after the operation and restoration after exhaustion.

## Where the GroupPath budget goes

On `06bdeb2e`, diagnostic counters around `unify_argument` found one
12,530,473-step comparison under `InducedGroupPathFromPres·`.
The coherence square still had 11,046,803 steps at the first expensive
argument at origin 2648 and ran out comparing a path with a metavariable
at origin 2655. In the experiment the first comparison cost 11,857,497
steps. Origin 2648 had 15,218,499 remaining. The path equation completed
with three assignments and a later argument at 2655 exhausted the budget.
The [measurements](../bench/history/2026_12_16_lossy_image_quotation/README.md)
separate work on a completed prefix from the cost of the full failure.

The next open question is how to compare a partial element on its
assigned faces without repeatedly opening the entire system.
