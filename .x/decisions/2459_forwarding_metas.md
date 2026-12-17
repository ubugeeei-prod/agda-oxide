# Compare captures through a saturated forwarding solution

## Observation

[Decision 2458](2458_body_pairs.md) left 6,132,642 opening steps
after failed capture comparisons in a sample of Cubical Woset.
The [new measurements](../bench/history/2026_12_18_forwarding_metas/README.md)
trace all 12,751 failures to a pair of flexible values at slot 4
inside a closure. Scanning more syntax to exclude that slot made
the workload more expensive. Inspecting the values revealed a
simpler equality. One meta had been solved by forwarding its four
arguments to the other in order.

## Decision

Use the existing conversion rules for beta reduction and congruence
in the shared evaluator. Sections 9.4, 14.7 and 22.4 of the owner's
*Dependent JIT Language Specification v0.1* distinguish this case
from specialization based on execution history. The check needs
only the current solutions and operands. It produces no plan or
runtime code. EvalJIT and RuntimeJIT keep their current contracts.

[Unify_bodies](../../agda-oxide/semantics/core/unify/unify_bodies.ml)
checks one closed solution in either direction. Consume one through
32 applications and exactly as many lambdas. From the outside in,
require each argument to be the next de Bruijn variable starting
at zero. The final head must be the other meta. Do not follow a
chain. [Unify_spines](../../agda-oxide/semantics/core/unify/unify_spines.ml)
still compares every actual argument. A differing argument, a
projection in the spine, a partial application or a local budget
limit leaves ordinary conversion in charge. Global exhaustion
propagates. Work specific to the head test is linear in the bounded
arity and shares the graph budget with the arguments.

## What a remembered pair means

Forwarding alone made the short prefix 153,828,633 steps more
expensive. It let larger graphs match, exposing repeated walks of
shared children whose equality depends on solutions. Keep the
existing lazy 2,048 buckets, 16 pairs per bucket, threshold of
eight steps and comparison lifetime. An ordered physical identity
check follows the short hash. Only a completed success can enter
the table.

* Store an independent pair at its previous size.
* A successful forwarding check, solved projection or hit on a
  solution-dependent pair marks every enclosing pair as dependent.
  Record two additional integers on such entries. The assignment
  count changes on a solve. The retraction count changes on rollback,
  even when another trial later reaches the same assignment count.
  Require both to agree on every hit.
* Only direct comparison in the existing post-solve context may
  admit or reuse dependent pairs. This requires unique inference
  with no flexible scrutinee, line or endpoint read, operand capture
  or rewriting. Exact lambda keys and separate spine comparisons
  remain independent of solutions. The syntax table still certifies
  only code.

The [Agda model](../../agda-oxide/semantics/core/unify/unify_bodies.agda)
proves ordered argument replay and reuse assuming the counter pair
identifies a solution state within one scope. It leaves saturation,
mutation and resource accounting to the implementation. The
[native tests](../../agda-oxide/semantics/core/unify/unify_bodies_test.ml)
exercise those boundaries, including a cached child under new
parents, another solve and a different trial at the original count.

## Remaining questions

Woset now completes at 488,885,099 root steps. Two applications of
`≺RespectsEquiv` in the weak extensionality proof account for 90.73%
of them. Which postponed equations account for repeated comparison
at assignment count 64,654? Measure their operands and dependencies
before choosing between avoiding a redundant retry and specializing
a recurring evaluation sequence. A shared solution count alone
cannot justify skipping work.

The five completed controls show no dependent hits. Join still
takes 0.611% more instructions and 3.824% more peak RSS in the
three-run medians. The current measurements do not isolate the cause.
