# Apply the accumulator before checking the fold step

Cedille's `subst.agda` passes a pattern lambda, an ordinary lambda and a
list to a right fold. It then applies the result to three more arguments.
The step takes these same three arguments after its element and accumulator.
Checking the step first ran out of binders. Checking just the seed first
left the item type of its empty list open when resolving a constructor.

When the result is still flexible and has more arguments, look for the
seed and step among the waiting operands. Require the seed's domain
and the result to have the same flexible head and convertible spines.
Only move the seed ahead of the step when earlier arguments are already
ready. Check ordinary explicit trailing arguments against the resulting
telescope, instantiating each codomain with the actual argument. Resume
the existing planner for the rest. Each checked argument stays in its
original application slot and is never checked twice.

The [safe example](../../agda-oxide/semantics/elab/expressions/head_order.agda)
proves the computation rule for a counter. The executable tests also
reject a wrong argument, a false equation and an unresolved goal. The
[measurements](../bench/history/2026_12_17_applied_fold/README.md)
use previously accepted roots. The approach leaves other operand orders
to the existing planner.
