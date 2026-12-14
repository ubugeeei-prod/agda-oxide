# Track a computed signal's dependencies dynamically

In `signals.graph`, a computed node names its dependencies once. A node
such as `if flag then a else b` therefore depends on `b` even while `flag`
holds, and a write to `b` reruns it. alien-signals instead records the
nodes a computed value read during its last run and links it only to
those. [Decision 1332](1332_typed_declarative_ui.md) listed this as an open
question; `signals.dynamic` answers it.

## Decision

- A computed node is a `Reader Γ A`: `give a`, or `read x k`, which reads
  node `x` and continues with its value. `run` evaluates a reader once and
  returns its value and the mask of the nodes it read.
- The store keeps, beside the values, the reads of every computed node's
  last evaluation (`Reads Γ`). A sweep visits nodes oldest first. A source
  takes its written value; a computed node reruns when its recorded reads
  meet the change mask, and records its new reads. Otherwise it keeps its
  value and its reads.
- The equality check of `signals.graph` stays: a rerun that gives an equal
  value leaves the node's change bit clear.
- `signals.dynamic` is a separate model beside `signals.graph`. The eager
  graph, the lazy model, the runtime and the website demos are unchanged.

## Theorems

| Name | Statement |
| --- | --- |
| `determined r` | `Agree (reads r old) old new → run r new ≡ run r old` |
| `sweep G s p` | After `propagate G p (eval G s) (track G s)`, `values ≡ eval G (apply G p s)`, `deps ≡ track G (apply G p s)`, and `Changes changed (eval G s) values` |
| `not-rerun G e r s p` | If `Agree (reads r (eval G s)) (eval G s) (eval G (apply G p s))`, the sweep of `computed G e r` logs nothing for the node and keeps its value `value r (eval G s)` |
| `other-cells-quiet G e r s p` | The same conclusion when `Unwritten G p (reads r (eval G s))`: every node it read is a cell that `p` does not write |

`Agree m old new` holds when every node marked in `m` has the same value
in both stores. `track G s` is the record of reads that an evaluation
from scratch gives. `sweep` shows that the recorded reads after a batch are
those of the last evaluation at the new values. A node that was not
rerun keeps reads that `determined` proves equal to them.

`signals.examples` runs `pick = if flag then a else b`: it first reads the
flag and `a`, a write to `b` reruns nothing, and turning the flag off reruns
it and records `b`.

## Not claimed

- **Transitive cells.** `other-cells-quiet` covers a node whose last reads
  are all cells. A node that reads a computed node reruns when that node
  changes, which `not-rerun` covers by values, not by cells written.
- **Unlinking.** Dropping a link from a node to a source it no longer reads
  is implicit: the recorded mask changes. Effects and disposal over dynamic
  links (`signals.runtime`) and the lazy pull of `signals.lazy` are not
  ported to readers.
- **`ui.compile`.** Compiled holes still read every cell
  ([decision 1363](1363_compiled_ui_views.md)). Moving them to readers
  would make their dependencies precise.

## Evidence

Pinned Agda 2.8.0 and Ag2O in all four evaluation modes check
`signals.dynamic` and `signals.examples`.
