# Reuse closed natural operands across indexed branches

Once the checked result descriptors identify the same builtin Nat at both
Boolean indices, validate the natural layout once and traverse both bodies
in source lowering order. Arithmetic surrounding a closed operand can differ
at each index. Keep one slot for the last successfully expanded declaration,
its lowered value, magnitude and full visit cost. A subsequent eligible use
of that declaration can charge its cost and return its value. A miss expands
the declaration by the ordinary traversal, including its internal aliases.
Every surrounding operation still checks its intermediate result.

The slot lives on the local stack for one specialization of one checked
revision and layout. It needs no invalidation on edits or synchronization
between callers. The checked global id and declaration order identify an
eligible use. A failed expansion never fills the slot. Bulk charging can
exhaust the budget even when the value is available. This implements the
immutable-input and observation conditions in §§14.5–14.6 of *Demand-driven
checking and JIT language specification v0.1* and the fixed step accounting
in §22.4. The [budget model](../../agda-oxide/semantics/scalar/scalar.agda)
proves that bulk charging agrees with repeated visits for every cost and
remaining budget. The executable tests cover arithmetic results and refusals.

The first implementation allocated a new entry on each miss and increased
the distinct-declaration workload from 392 to 432 heap bytes. The local
slot reduced this to 320 B. Frame-offset specialization improved in all
twelve pairs. Complete fresh-process calls showed a small regression on
both inputs. The frequency of repeated operands in application workloads
and the benefit of retaining more than one operand remain open.
[Measurements and replay](../bench/history/2026_12_13_natural_operands/README.md)
