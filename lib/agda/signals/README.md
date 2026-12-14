# Signals

`ag2o-signals` is an executable model of a fine-grained reactive graph after
[alien-signals](https://github.com/stackblitz/alien-signals): source signals,
computed nodes, effects, batched writes and disposal. The runtime state is
an explicit value passed from operation to operation, so a backend can keep
it in one mutable store. [Decision 1332](../../../.x/decisions/1332_typed_declarative_ui.md)
describes the architecture.

| Module | Contents |
| --- | --- |
| `signals.graph` | Graphs, from-scratch evaluation, batches, the propagation sweep and its theorems |
| `signals.runtime` | Effects, the subscription table, commits, disposal and their theorems |
| `signals.lazy` | Lazy computed nodes: observed nodes recompute, others go stale until read |
| `signals.dynamic` | Dynamic dependencies: a computed node reruns only when a node it read last time changed |
| `signals.examples` | A counter graph whose runs both checkers evaluate |

A graph lists its nodes oldest first, and a computed node can only name
earlier nodes, so every graph is acyclic and its declaration order is a
topological order. A commit applies one batch, sweeps it through the graph
once, and runs each effect with a changed dependency once.

## Theorems

| Name | Statement |
| --- | --- |
| `sweep` | Glitch freedom: after a batch every node holds the value a fresh evaluation of the new sources gives, and the change mask is exact |
| `ordered` | The sweep's log ascends strictly, so no node runs twice and each runs after the nodes it can read (`position-below`) |
| `log-demand` | A computed node runs exactly when one of its dependencies changed (`demanded-moved`, `undemanded-same`) |
| `quiet-changes`, `quiet-log` | An empty batch changes and recomputes nothing |
| `read-after-write`, `last-write-wins` | Reading a written signal returns the last value written in the batch |
| `batch-equivalent` | One sweep of two combined batches leaves the values of two sweeps in turn |
| `commit-reads-fresh` | Effects run against the freshly evaluated values |
| `commit-once` | An effect runs at most once per commit |
| `*-well-formed` | Every operation keeps the cache consistent and the subscription table equal to the live effects' dependencies |
| `dispose-gone`, `gone-forever`, `disposed-silent` | Disposal leaves no subscription and the effect never runs again |

`signals.graph` is eager: a commit recomputes every node with a changed
dependency. `signals.lazy` adds alien-signals' pull phase. Only observed
nodes, a set closed under dependencies, recompute in a sweep; any other
computed node whose inputs may have changed goes stale and keeps its old
value. A read refreshes the stale ancestors of the node it reads, the node
and everything it depends on, and no other node.

| Name | Statement |
| --- | --- |
| `lazy-sweep` | After a lazy sweep every clean node agrees with evaluation from scratch with an exact change bit, every observed node is clean, and the invariant holds for the next sweep |
| `only-live` | Only observed nodes recompute |
| `read-fresh` | A read after any lazy sweep returns the value of evaluation from scratch |
| `read-local`, `read-only-ancestors` | A read refreshes only the stale ancestors of the node it reads: every other node keeps its value and stale bit, and only ancestors are recomputed |
| `read-before` | After a read the invariant holds again, with the read's ancestors refreshed |

`signals.dynamic` replaces a computed node's fixed dependency list with a
`Reader`, a program that reads earlier nodes one at a time, so the nodes it
reads may depend on the values it read, as in `if flag then a else b`. The
store records each computed node's reads from its last evaluation, and a
sweep reruns a node only when one of those nodes changed.

| Name | Statement |
| --- | --- |
| `determined` | A reader's value and reads depend only on the nodes it read: `Agree (reads r old) old new → run r new ≡ run r old` |
| `sweep` | After a batch every node holds the value of evaluation from scratch, its recorded reads are those of that evaluation, and the change mask is exact |
| `not-rerun` | A computed node none of whose last reads changes does not rerun and keeps its value |
| `other-cells-quiet` | A batch that writes only cells the node did not read in its last evaluation never reruns it |
| `log-demand`, `not-demanded` | A sweep's log lists exactly the nodes whose recorded reads meet the change mask, and a node none of whose reads changed is not among them |

A reader may also `consult` a getter together with the mask of the nodes it
depends on and a proof of that (`Local`), which is how a reference to a cell
reads in `ui.compile`.
