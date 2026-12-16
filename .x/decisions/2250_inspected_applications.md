# Share a read-only comparison through retained applications

The coherence proof for `PropTrunc→Group` in Cubical GroupPath repeats
two operations. Conversion opens the same function on both sides of
an equation. Later, termination checking quotes large solved arguments
to look for a recursive occurrence.

During a lossy inspection, try congruence on calls with the same head.
Check every argument under the *same* inspection. This preserves a
request to replay solving anywhere inside the call, including erased
evidence. The [earlier experiment](2230_retained_arguments.md) started
a separate read and requested replay even for rigid arguments. Here
a successful read of equal arguments suffices. On mismatch compare
the images as usual, since the function may ignore an argument.
Keep operand capture, rewriting and assignment on the existing paths.
The Agda model proves the one-way implication for argument lists.

Extend [the small reachability scan](2240_clause_reachability.md) only
for clause discovery. A single solved argument can contain over a
million nodes. After 65,536 visits, charge blocks to the step budget
and stop after another 2²³ visits. Bound the list of distinct solved
metavariables at 256. At either limit or on an uncertain reference,
use ordinary expansion. Original instance terms still contribute edges.

[Measurements](../bench/history/2026_12_16_inspected_applications/README.md)
cover the coherence prefix, a late recursive call and the previous
regression inputs. The full file still exhausts its default budget.
How much of the remaining cost comes from opening dependent record lines?
