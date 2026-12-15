# Separate the termination check into its existing phases

The entry point coordinates components, the size-change graph, and the
final diagnostic. Component setup owns the original trees and exposes
only the confirmed definitions while evaluating clause information. The
matrix builder, argument shape reader, clause reducer, call collector,
and branch walker share the same graph and current branch within a check.
Inlining and bounded term visits retain their existing algorithms.

The native test executable runs all 64 named cases, including the
comparison against pinned Agda verdicts for 1,500 generated call graphs.
The public specification module re-exports the eight focused modules
and the install rule carries their dependencies. Agda 2.8.0 and all four
Ag2O checking modes accept the specifications.

The largest file in the split is 560 lines. Paired measurements on the
same proof and native test cases found no detectable CPU-time change.
See the [termination split measurements](../bench/history/2026_12_15_termination_phases/README.md).
