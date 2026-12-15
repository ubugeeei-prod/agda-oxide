# Widen a family metavariable through its distinct arguments

Generalization gives a fresh signature metavariable access to the
generalized parameters so later clauses can determine it. The first
occurrence of a family metavariable may apply it at a variable the
metavariable already receives from its surrounding context. Unification
then cannot choose a position for that variable when widening the family.

When the first occurrence lacks a distinct-variable context spine, look
for another occurrence of the same family metavariable applied to distinct
context variables in order. It may use fewer arguments, as when the
signature contains the family itself as well as its values at particular
indices. Reuse the usual scoped unification for the widening and charge
the additional search to the work budget. The native regression checks
that a body can determine a family whose universe levels are generalized
and that a signature with no determining use still rejects the hole.
Pinned Agda 2.8.0 gave the same outcomes.

The [pinned replay](1930_type_topology_substitution.md) checks four
previously uncounted TypeTopology files in every evaluator mode with
identical output. Without the change,
`ReflexiveGraphs/UnivalentFamilies.lagda` and its dependants
`Examples.lagda` and `index.lagda` failed on the omitted family in
`is-equiv (id-to-equiv-family x y)`. They now check 14, 136 and zero
local definitions respectively. `Properties.lagda` already checked 34
definitions after the [mixfix change](1933_mixfix_binding_holes.md) and is
counted here after the four-mode replay. Pinned Agda 2.8.0 checked each
fresh root with the manifest flags and `--no-libraries --double-check`,
reusing dependency interfaces from checked imports in the clean export of
pin `db9692d2733ffa5dca6256b6ad35e61cc53ccce3`.

The full native elaboration alias passed, including 39 generalization
cases, its differential case and the existing projection-budget tests.
Format and lint passed. In alternating same-output reference-mode
samples on pinned OxCaml 5.4.0+ox, median user time was 0.717 s before
and after for the original `UnivalentClosureProperties.lagda`, 0.216 s
before and 0.197 s after for the original `PCF/Lambda/Substitution.lagda`,
and 0.330 s before and 0.338 s after for a scratch
`UnivalentFamilies.lagda` that explicitly gives `{B = B}` at both calls.
The explicit control ranged from 0.316–0.465 s before and 0.314–0.508 s
after across six samples per build. Peak RSS grew by up to 0.7 MB on
closure properties and remained within 0.3 MB on substitution. The
explicit control varied more between runs than its medians varied between
builds.

The baseline is `9a4cbf633`, binary SHA-256
`2780bb110cc11291026e7598294afd290efe5776027f8c2696f2e6ab65462c6c`.
The candidate binary SHA-256 is
`cd0da09061ebbb9e792ef10321a9b220246e7e7c2a303e81b8bc2736203d14b8`.
See the [verified additions](../bench/history/2026_12_15_type_topology_reflexive_graphs/additions.txt),
[replay records](../bench/history/2026_12_15_type_topology_reflexive_graphs/replay.tsv),
and [raw samples](../bench/history/2026_12_15_type_topology_reflexive_graphs/samples.tsv).
