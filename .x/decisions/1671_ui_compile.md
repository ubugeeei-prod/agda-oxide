# Separate the stages of UI compilation

Keep the parameterized `ui.compile Backend` entry point, the compiled
runtime and the proofs `start-agrees` and `trace-agrees` together.
Re-export the rest of the original interface explicitly from four
adjacent modules. This keeps [compiled views](1363_compiled_ui_views.md)
and [per-item holes](1375_per_item_list_holes.md) available to existing
callers, including the record projections used by `ui.core_examples`.

- `ui.compile_readers` interprets actions on cells and derives the readers
  of a view's first render.
- `ui.compile_templates` builds the template, its holes and list tables.
- `ui.compile_graph` wires the holes to the cells and proves which
  dependencies each sweep demands.
- `ui.compile_lists` reconciles items, preserves node identity and proves
  that the filled template agrees with server rendering.

All definition and proof bodies are unchanged. The longest file is
591 lines. Agda 2.8.0 double-checked `ui.core_examples` and its imports
with safety, erasure and `--without-K`. The UI library passed Ag2O in
all four evaluation modes. The examples check counters, local updates,
list reordering and edits after a reorder.

The [compiled todo probe](../bench/history/2026_12_15_ui_compile/README.md)
gave the expected text on all calls. Its JavaScript grew by 10,876 bytes
with the additional parameterized imports. Whether the emitter can eliminate
these forwarders without changing calling conventions remains open.
