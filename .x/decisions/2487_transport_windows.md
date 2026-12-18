# Retain transport comparisons according to their direct captures

## Evidence

[Decision 2461](2461_transport_bases.md) left 401 expensive inspections of
unprojected bases at the two calls to `≺RespectsEquiv` in Cubical Woset.
Comparing the two constructor fields independently was attractive because a
rebuilt field can prevent reuse of its sibling. The [experiments](../bench/history/2026_12_18_transport_windows/README.md)
found only 12 one-field hits in the paired trial. In a sample of large
comparisons the blocked field alone reached 99.84% of the words reached by
both fields together. A separate 32-entry queue of fields lost enough
whole comparisons to increase the work.

The next use of a large environment is often close. In the diagnostic queue
all 26 hits with a largest direct environment of 18 cells used its newest
entry. Smaller captures also saw useful hits past position 16.

## Policy

Keep both ordered inputs of a completed inspection. At admission,
[Unify_transport](../../agda-oxide/semantics/core/unify/unify_transport.ml)
peeks at all four direct operands and counts the environment cells of
lambdas and Pi codomains against one shared allowance. A suspended
operand, a pending call or a total above 32 precludes admission. Stop at
the first overrun. Shared cells count at each occurrence. Only the
diagnostic traverses the reachable graph.

Keep a FIFO of up to 24 entries for totals through 22. Use three entries
for totals from 23 through 32. The values reflect the measured distances
and the observed concentration of large graphs. They are heuristics.
Each entry records the selected capacity. On the first admission in
another class or retry context, discard the previous group. Thus checking
the newest entry at insertion suffices to keep the whole table homogeneous.
An unsuccessful or declined comparison publishes nothing. Hits never
renew an entry.

Retain the same per-pass lifetime, admission cost, graph probes, depth
checks and state guards. The binder level still has to match on lookup.
The length test controls retention only. The [local model](../../agda-oxide/semantics/core/unify/unify_transport.agda)
assumes a completed independent read on the same inputs. The [tests](../../agda-oxide/semantics/core/unify/unify_transport_test.ml)
cover all four positions, width boundaries, a rebuilt wide comparison,
changed captures, replacement order, rollback, pending calls and changes
to the retry context. The model does not prove implementation refinement.

The owner's *Dependent JIT Language Specification v0.1*, sections 9.4,
14.7 and 22.4, separates reuse of previous checks from compiling
evaluation operations. This policy belongs to shared conversion. It
creates no executable plan and leaves both JIT trust boundaries unchanged.

## Tradeoffs and open question

The Woset root saves 7,699,729 steps. The largest measured graph reachable
from the table shrinks by 57.25%. The process peak changes little on
Woset and rises 9.40% on the polynomial control despite fewer instructions.
A small direct environment can reach large syntax and captured values.
How much of that process peak occurs during the two affected imports,
and how much follows them during later elaboration?
