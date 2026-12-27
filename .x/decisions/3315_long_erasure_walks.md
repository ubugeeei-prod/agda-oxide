# Limit collisions in long erasure checks

The alternating pair example in metas_erasure_test constructs many
distinct nodes with the same short hash prefix. A child can displace
the next sibling's entry on every descent. This also affects inferred
solutions in Equality's Modality.Basics.

Start with the single probe from [3310](3310_sibling_erasure_checks.md).
After 262144 visits, inspect a longer bounded prefix and use the same
8192 slots as 1024 buckets of eight entries. Search newest first.
A lookup spanning the transition may still publish to one slot. Every
hit requires the same identity and scope checks, regardless of how an
entry was placed. Charge the usual visit and depth check on every hit.
No entry survives the solution that created it.

The new test checks an alternating graph and rejects an erased final
argument. The reduced 22-layer control passes Agda 2.8.0 with double
checking. Does the wider lookup help other large solution checks?

See the [control measurements](../bench/history/2026_12_21_long_erasure_walks/README.md).

## Read the names first

`Container` in Equality mentions nothing erased, but the library passes `--erasure`.
Each solution was therefore walked with its types. Four solutions of one proof took 13
to 15 million steps each, and the module ran out of steps. The walk opened every lambda
and evaluated the type of every head to learn which arguments exist at run time.

Agda's `usableMod` reads the solution as it is written and does not unfold a call, whose
definition passed its own check.
[`metas_erasure_names.ml`](../../agda-oxide/semantics/elab/constraints/metas_erasure_names.ml)
does the same with [`value_graph.ml`](../../agda-oxide/semantics/core/term/value_graph.ml),
which evaluates nothing. It reads every environment cell and every argument, erased or
not. If no erased name, erased variable or open metavariable occurs, every position is
usable. Otherwise the check with types decides as before, so no solution is newly
rejected.

The [specification](../../agda-oxide/semantics/elab/constraints/metas_erasure_names.agda)
proves that a term without erased names is usable, and that a call of a checked
definition is usable when the argument of its run-time parameter is. Agda 2.8.0 accepts
it with double checking. It does not cover the traversal of shared nodes.

`Container` now needs fewer than 40 million steps instead of more than 100 million.
Reading calls by name but still following types saved nothing on the four large
solutions.

[Measurements](../bench/history/2026_12_26_erasure_names/README.md).
