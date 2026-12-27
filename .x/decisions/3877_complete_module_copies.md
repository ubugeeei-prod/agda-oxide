# Complete the copies of a module at once

`Locales/PatchIsStone` of TypeTopology checked alone in 8 seconds, but
`Locales/index`, which imports it, ran out of steps in the same file at 70:8. The result
depended on the modules that had been loaded before.

## The boundary of completed definitions

The checker remembers up to which definition everything is complete. For the definitions
below this boundary it compares the names of calls before their results, and keeps the
names in solutions. The boundary moved only when a group of definitions closed, or when
the current module had loaded an import.

`open M a` and `module N = M a` copy the members of `M`. In `PatchIsStone` 581 copies are
made before the first definition. If one of the later imports was not loaded yet, loading
it moved the boundary above the copies made so far. If `Locales/index` had loaded all of
them already, nothing did, and the first definition was checked against copies that
counted as unfinished. Two comparisons then took 75 and 24 million steps instead of
400,000.

[`complete_copies`](../../agda-oxide/semantics/elab/declarations/declarations.ml) moves the
boundary after every `open`, `import` and module application, under the conditions that
hold when a group closes. A copy refers to finished definitions only, so there is nothing
to wait for. Copies inside an open group or a local block still wait for its end.

## The metavariables an equation waits for

`DedekindReals/index` stopped in `DedekindReals/Extension` at 702:30. `Extension` alone
needed between 90 and 100 million of its 100 million steps. In stack samples 14% of the
time went into listing the metavariables of postponed equations during instance search,
by reading both sides back in full.

[`equation_blockers`](../../agda-oxide/semantics/elab/constraints/instances_witness.ml)
first reads a bounded part. If the graph of the value then reaches no other open
metavariable than those already found, the rest cannot add one and is not read. This uses
[`Value_graph.may_hold_meta`](../../agda-oxide/semantics/core/term/value_graph.ml), which
visits a shared part once and stops after 65,536 steps.
Its [specification](../../agda-oxide/semantics/core/term/value_graph.agda) proves that
every metavariable of every reduct is known if the search finds no other one.

`Extension` now checks with 90 million steps, and `DedekindReals/index` checks.

[Measurements](../bench/history/2026_12_27_complete_module_copies/README.md).
