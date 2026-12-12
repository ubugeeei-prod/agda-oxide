# Observe coinductive paths after termination

The projection restriction in [0891](0891_coinductive_path_projections.md)
stopped the map identity on streams and a local coinduction principle.
Keep the lazy copattern tree. Retain the two faces of each dimension
until the recursive group closes, including local definitions. Run
termination before observing fields, compare whole tails by conversion,
and finish any resulting obligations. Reject leftover faces at module exit.

An interval pattern consumes a column in the call matrix. It cannot
justify structural descent. Later arguments can, as in the recursive
lookup after tabulation. A typed explicit lambda at one endpoint can
determine the function type once other operands have been checked.
Treat a path application of a copattern as an elimination of the call.
Keep all subsequent projections when counting guards. Visit level,
family, endpoints and arguments outside the guarded position.
The record planner establishes the result head after interval patterns.

Agda 2.8.0 with `--double-check` and agx agreed on two positive and
nine negative examples covering nested paths, local definitions,
incorrect faces, a nondecreasing call and a cancelled guard. The
native tests detected all three independent mutations (drop queued
faces, add eliminated projections, shift the structural mask) and
passed after restoration. The `GuardDepth` specification in
`termination.agda` proves strict depth comparison under a common
observation budget and impossibility at equal depth. It does not
verify the implementation of the call graph.

The [paired measurements](../bench/history/2026_12_13_guarded_paths/README.md)
cover a previously accepted coinductive path. All 166 candidate pinned
Cubical roots checked together and Agda accepted their combined importer.
Can a path with an untyped lambda infer its carrier before a split
without committing prematurely to a function? That case remains open.
