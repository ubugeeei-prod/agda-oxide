# Specialize private transport bounds after a solve

[Projected Glue readback](1894_glue_path.md) leaves a variable amount
of work before the path consumer runs. In the [census](../bench/history/2026_12_15_glue_bounds/README.md)
the first nine bound searches explain all variation in that phase of
the 1,766 expensive openings. They account for only 151,952 of its
1,395,216 ticks. They also write 23,781 shared entries. Skipping those
writes can change the cost of later reductions.

Search the whole checking workload for the same operation. After the
solution counter advances inside a record-line scope the shared table
is unavailable. A live search then starts with its own empty scratch.
The 6,087 calls with a mismatched counter consumed 8,716,516 ticks.
Choose this case for [EvalJIT](../../agda-oxide/jit/eval/README.md#reuse-a-private-transport-bound).
Preserve the existing admission policy, installed evaluator and
RuntimeJIT. This follows the distinction between checking and program
execution in sections 14.7 and 22.4 of the dependent JIT language
specification v0.1.

Record only a completed pure search under a fixed evaluator. Guard the
current solution, meta and demand state, closure code, capture policy
and live operands. Compare rebuilt wrappers only at the two visits
known to precede the identity table. Below them preserve the original
identities. A unit test demonstrates that substituting a structurally
equal sibling can add eight ticks. Keep only weak references to code
and operand keys. Decline uncertain depth, insufficient fuel and
speculative state. Charge the entire observed cost on a hit.

Use eight buckets with twelve versions each. Four more ways bought
four extra hits at a cost of 32 slots. Lowering the recording threshold
from 256 to 128 ticks recovered only 2,011 more ticks. A valid hit
avoids walking the operand graph with a fixed bound on lookup work.
A miss still pays for the ordinary traversal.

The experiment replaced 4,287,309 ticks of traversal in 2,595 hits.
Separate replays matched. Median retired instructions fell 1.66% on
the fixed prefix with earlier rules. This rule alone saved 1.33% at
100 million steps and 1.30% after integrating the record section fix.
Simulation still exhausted every budget.
Keep the rule experimental. The [safe model](../../agda-oxide/jit/eval/transport_bound.agda)
assumes observation validity and the initial table delay. The live
driver uses TrustedEval.

The number of hits stayed flat through 600 million steps. Can a
specialized shallow walk perform the exact shared reads and writes
cheaply enough to pay for its guards? Can it keep the same cost when
an operand becomes suspended? Which completed inputs justify deploying
the private rule?
