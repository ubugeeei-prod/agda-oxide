# Mount every list item with its own holes

After [decision 1370](1370_precise_compiled_holes.md), a list or a keyed
list in `ui.compile` was still one region hole. A write to any cell that one
item read rendered the whole list again, and the template had no node
identity for an item. The coordinator asked for per-item holes: each item
gets its own compiled state, a kept key keeps its node, and an action reruns
an item's holes only when that item's reads changed.

A static graph cannot hold one node per item, because the number of items
changes at run time. The list therefore keeps a table beside the graph.

## Decision

- **A list is a `listing`.** `compile` turns `each` and `for` into
  `listing key eq reader item`. `each` keys an element by its position and
  `for` by its key. `item x` is the compiled template of the element's view.
  A listing adds no hole to the graph.
- **Tables.** `Tables t` holds one `Table` per listing of `t`. A table
  records the list that the list's reader gave last, the cells that reader
  read (`seen`), and the mounted items in order. An item records the element,
  its `Entry` (key and DOM node) and a `Mounted` state: the values and reads
  of its own `signals.dynamic` graph over the same cells, and the tables of
  its own lists. Lists nested inside an item are therefore mounted per item
  as well. Nested components stay coarse `region` holes.
- **Refreshing.** `act` sweeps the static graph as before, then refreshes
  the tables against `cell-changes`, which compares each cell with its
  previous value. A table whose `seen` cells meet a changed cell reruns its
  reader. It then reconciles with `ui.keyed.reconcile`: the entries are
  `reconcile eq old-entries new-keys n`, and every item is mounted from
  scratch. Any other table keeps its list and entries, and each item sweeps
  its own graph with its own recorded reads. New nodes are numbered from the
  state's `unused` counter.
- **Reports.** A pass returns what it reran: `relisted` for a list that
  reconciled, and `item-reran node positions` for an item whose sweep reran
  holes. `reruns h a st` exposes this for an action.
- **The list's reader is not a graph node.** A computed node of
  `signals.dynamic` needs a decision of equality for its value. `each` and
  `for` do not carry one for their elements, and `ui.core`'s layouts are
  frozen by [decision 1356](1356_ui_core_erased_indices.md). The table keeps
  the reader's value and reads itself, and it applies the same rule a node
  would: rerun when a recorded read changed.

## Theorems

`ui.compile` proves these. `cells` is the `Cells Γ` of the store, `cm` a
change mask with `Changes cm e e′`, and `refresh` the pass over the tables.

| Name | Statement |
| --- | --- |
| `compiled cells v e tb live vs` | `Live (compile v) e tb → fill (compile v) tb (fill-env (compile v) e vs) ≡ render (view-at e v)` |
| `start-agrees`, `trace-agrees` | Unchanged statements: the compiled output equals `render (view-at …)` at the start and after every action of any trace |
| `act-consistent` | `Consistent st → Consistent (act h a st)`, where `Consistent` now also requires `Live cells t (written st) (tables st)` |
| `refresh-live` | `Changes cm e e′ → Live t e tb → Live t e′ (Pass.made (refresh t cm e′ tb n))` |
| `list-quiet` | `Changes cm e e′ → Agree (Table.seen tb) e e′ → refresh (listing key eq r g) cm e′ tb n ≡ sweep-table (λ x node m k → refresh-item (g x) cm e′ node m k) tb n` |
| `list-reconciled` | `meets cm (Table.seen tb) ≡ true → entries (Table.members (Pass.made (refresh (listing key eq r g) cm e tb n))) ≡ reconcile eq (entries (Table.members tb)) (keys key 0 (elements p r e)) n` |
| `list-keeps-nodes` | `node-of eq k (entries (Table.members tb)) ≡ just m → k ∈ keys key 0 (elements p r e) → node-of eq k (entries (Table.members (Pass.made (refresh (listing key eq r g) cm e tb n)))) ≡ just m` |
| `item-reruns` | `Pass.reran (refresh-item t cm e node m k) ≡ rerun-of node (positions (demand (wiring cells t) (changed sw) (Mounted.recorded m))) ++ Pass.reran (refresh t cm e (Mounted.inner m) k)`, where `sw` is the item's sweep |
| `sweep-log`, `sweep-quiet` | A sweep of any mounted template logs exactly its demanded holes, and a hole whose last reads kept their values is not demanded. `act-log` and `hole-not-rerun` are these facts for the static graph |

`Live t e tb` says that every table of `t` agrees with the cells `e`. Its
list and reads are those of its reader at `e`, its items are the list's
elements in order, and every item's graph equals its graph evaluated from
scratch at `e`, recursively. `refresh-live` proves this invariant by
induction over the template and over each table. A swept item stays
consistent by glitch freedom of its own graph (`swept`, which `act-consistent`
also uses). A mounted item is consistent from scratch (`mount-item-live`). A
quiet list keeps its value by `determined`. Induction over a trace then gives
`trace-agrees`. `listed-output` and `filled-items` show that the items'
outputs, joined in order, are `ui.ssr`'s `items` for the list's elements.

`ui.core_examples` compiles a keyed todo list whose items each read their
own text cell. Every result below is checked by evaluation:

- Editing the second todo reports `item-reran 1 (4 ∷ []) ∷ []`: one hole of
  the item at node 1, and nothing else. The static graph logs nothing.
- Reordering reports `relisted ∷ []`, and the entries become
  `(2 ↦ 2) ∷ (0 ↦ 0) ∷ (1 ↦ 1) ∷ []`, so every todo keeps its node.
- After the reorder, the same edit again reruns only node 1's hole.
- The outputs after the edit and after the reorder are the expected lists.

## Not claimed

- **State of kept items across a list change.** When a list reruns its
  reader, a kept key keeps its node, but its item is mounted from scratch.
  `ui.core`'s items carry no decision of equality, so the table cannot tell
  whether a kept key's element changed. Every hole of every item reruns on
  that action, and nested lists inside the item get fresh nodes. Precision
  per item (`item-reruns`) holds for actions that leave the list quiet.
- **Fresh and distinct nodes.** New nodes come from a counter that moves
  past the list's length. That the counter never reuses a live node, and
  that entries hold distinct nodes, is not proved. With duplicate keys,
  `reconcile` gives a key that was shown its first node every time.
- **Cost.** Each item's graph has the cells at its bottom, so its sweep
  compares every cell again. `cell-changes` compares them once more for the
  tables. Sharing one cell layer is not modelled, and no time bound is
  claimed. The precision theorems count holes that rerun, not comparisons.
- **The list's reader as a node.** The table's reader is checked against
  `cell-changes` rather than by the graph's `demand`. Its rule is the same,
  but `act-log` does not list it; `reruns` reports `relisted` instead.
- **DOM moves.** The entries say which node shows which key. A patch that
  moves, inserts and removes nodes accordingly, like `ui.view.plan` for a
  template, is not modelled.
- **Nested components.** A `nested` component is still a coarse region
  hole.

## Evidence

Pinned Agda 2.8.0 with `--ignore-interfaces --double-check` and Ag2O in all
four evaluation modes check every module of `lib/agda/ui`, including
`ui.compile` and `ui.core_examples`.
