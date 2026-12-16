# Homotopy group base

The [additional root](additions.txt) raises the cumulative lower bound from
[865](../2026_12_16_per_module_budget/checked.txt) to
[866 of 1,257](checked.txt) (68.89%). The earlier results span several builds.
The [source hash](sources.sha256) matches the original file at Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f. Agda 2.8.0 accepted the same
source with `--no-default-libraries` in a separate archive of that revision.

The [four runs](integration.tsv) each reported 225 definitions. Each used a
fresh process on an Apple M5 Pro with the pinned OxCaml release build of
the checker in 3b2c6e53f. From the library root run
`ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact Cubical/Homotopy/Group/Base.agda`.
All modes used the default per-module step budget. Concurrent work on the
host makes these single-run timings unsuitable for ranking the modes.

The checker now follows [composition carriers](../../../decisions/2289_composition_carrier.md),
resolves [local indices](../../../decisions/2295_local_indices.md), aligns
[implicit field arguments](../../../decisions/2296_implicit_fields.md) and
checks [Boolean edges](../../../decisions/2298_boolean_edges.md) and
[refined cells](../../../decisions/2303_refined_cells.md).
Group.Join still reports an unsolved implicit argument at line 270.
