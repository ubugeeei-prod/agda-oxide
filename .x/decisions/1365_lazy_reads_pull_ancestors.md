# A lazy read refreshes only the ancestors of the node it reads

`signals.lazy` lets unobserved computed nodes go stale during a sweep. Its
first read refreshed every stale node in the graph, which does more work
than alien-signals' pull. alien-signals walks only the dependencies of the
value being read. This record makes the model's read do the same.

## Decision

- `ancestors G x` is the node `x` together with every node it depends on,
  transitively. `needs` closes a mask under dependencies in one pass from
  the newest node to the oldest. A node reads only older nodes, so the pass
  sees a node's readers before the node.
- `pull G vs st n` refreshes, oldest first, the stale nodes that `n` marks.
  A refreshed node becomes clean and its position is logged. Every other
  node keeps its value and its stale bit.
- `read G vs st x` looks `x` up after `pull G vs st (ancestors G x)`. The
  whole-graph `refresh` stays as a specification, used by `refreshed`.
- `mark`, `mark-here` and `mark-keeps` move to `signals.graph`, so that
  `signals.lazy` and `signals.dynamic` share them.

## Theorems

| Name | Statement |
| --- | --- |
| `read-fresh` | After any lazy sweep from a store satisfying `Before`, `read G (values r) (stale r) x ≡ lookup (eval G (apply G p s)) x` |
| `read-local` | `bit (ancestors G x) y ≡ false` → `y` keeps its value and its stale bit |
| `read-only-ancestors` | The pull's log is a `Sublist` of `positions (ancestors G x)` |
| `read-before` | After the pull, `Before` holds again for the same sources |
| `pull-fresh`, `needs-closed`, `ancestor-self` | Every node of a closed mask is fresh after the pull, `needs` returns a closed mask, and a node is its own ancestor |

`signals.examples` sweeps the counter graph with nothing observed. Both
computed nodes go stale. Reading the parity then refreshes the parity
alone, and `shown` stays stale.

## Not claimed

- The pull refreshes each stale ancestor. It does not compare the new
  value with the old one, so it does not skip a node whose inputs were
  refreshed to equal values, which alien-signals' version check can do.
- Reads still go through the whole-graph pass of `needs` and `pull`. Their
  work is linear in the size of the graph, though they recompute only
  ancestors.
- The pull does not record change bits for the next sweep. `read-before`
  shows that the invariant of the next sweep holds.

## Evidence

Pinned Agda 2.8.0 and Ag2O in all four evaluation modes check
`signals.graph`, `signals.lazy`, `signals.dynamic`, `signals.examples` and
every module of `lib/agda/ui`. Ag2O builds the website's three demos to
the same JavaScript as the committed copies.
