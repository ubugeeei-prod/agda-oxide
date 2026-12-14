# Compiled holes read only the cells they need

In [decision 1363](1363_compiled_ui_views.md), every hole of a compiled
view was a computed node of `signals.graph` that read every cell, so a write
recomputed every hole. [Decision 1364](1364_dynamic_signal_dependencies.md)
added dynamic dependencies in `signals.dynamic`. The coordinator asked that
holes become `signals.dynamic` readers, so that a write reruns only the
holes that read the written cell.

## Decision

- **References name their cells.** `ui.core`'s `R` must be a function
  `Set → Set`, so a reference cannot hold its typed position, which lives
  in `Set₁`. Instead, `Ref Γ A` now carries `cell : Mask Γ`, the cells its
  getter reads, and `local : Local cell get`, a proof that the getter
  depends on those cells alone. `ref x` marks `x`; `fixed a` marks nothing.
- **Readers consult.** `signals.dynamic`'s `Reader` gains `consult m g l k`,
  which reads through a getter `g` that the mask `m` covers, and records
  `m`. `determined` covers it, so the sweep theorem holds for readers that
  consult. `_>>=ʳ_` composes readers.
- **Holes are readers.** `signal-reader`, `props-reader` and `draw` mirror
  `ui.ssr`'s first render, but read a cell only when the render reaches it:
  a switch reads the branch it shows, a list the items it has, and a
  Suspense boundary its fallback only while its content waits. `drawn` and
  `signal-read` prove that each reader gives what the first render gives.
  A hole's `Bind` holds its reader, which `lift-reader` moves above the
  cells into the graph.
- **The runtime keeps reads.** The compiled state records each hole's reads
  from its last evaluation, and an action sweeps with them.

## Theorems

| Name | Statement |
| --- | --- |
| `start-agrees`, `trace-agrees` | Unchanged statements, now over the `signals.dynamic` graph |
| `act-consistent` | An action keeps `cache ≡ eval wiring …` and `reads ≡ track wiring …` |
| `act-log` | `log (sweep-after …) ≡ positions (demand wiring (changed …) (reads st))`: an action reruns exactly the holes whose recorded reads meet the change mask |
| `hole-not-rerun` | If every node a hole read last time keeps its value, its `demand` bit is clear, so it is not rerun |
| `hole-kept` | A hole whose change bit is clear keeps its value |
| `log-demand`, `not-demanded` (`signals.dynamic`) | The same two facts for any graph of readers |

`ui.core_examples` compiles two counters side by side: incrementing the
first logs only the position of its own hole.

## Not claimed

- **Regions.** A list, a keyed list or a nested component is still one hole.
  Its reader is precise, but it rerenders the whole region when any cell it
  read changes. [Decision 1375](1375_per_item_list_holes.md) mounts every
  list item with its own holes.
- **Lawful setters.** `local` constrains a reference's getter, not its
  setter. The sweep compares every cell after an action, so the change mask
  stays exact whatever the setters do.
- **Cells as nodes.** `hole-not-rerun` is stated about the nodes a hole
  read. A hole reads only cells, but that is not proved as a separate fact.

## Evidence

Pinned Agda 2.8.0 and Ag2O in all four evaluation modes check
`signals.dynamic`, `signals.examples` and every module of `lib/agda/ui`.
