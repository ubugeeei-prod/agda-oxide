# Separate bounded HIR output from traversal

Keep `Hir_dump.render` and its public error type unchanged. The driver
chooses parentheses, traverses terms and declarations, and emits pending
metavariables. The private `Hir_output` module owns output state, limits,
name disambiguation, escaping and literal spelling. Preserve the checks
before allocation and before appending bytes. Explicit `@ shared` arguments
on the reference and Boolean printers keep them usable as callbacks over
the checked arena's shared arrays across the module boundary.

Run the same 22 named cases in order in one executable. Keep the three
snapshot dependencies and register name and boundary cases from the
output test module. All eight repository HIR cases in the conformance
inventory passed. Dumping three checked programs before and after gave
identical output across 185,791 bytes. The largest dump succeeded at
137,568 bytes and exited with resource status 3 and empty stdout with
a budget of 137,567 bytes.

Move the ordered emission and byte budget models to `hir_output.agda`
and publicly re-export them from the precedence and parsing model in
`hir_dump.agda`. These specifications cover abstract tokens and costs.
The executable comparisons check actual output bytes. Upstream Agda
and all four processor modes accepted both proofs. Dune installs both.
Remove the two migration ceilings. The largest source here is now
545 lines.

[Measurements](../bench/history/2026_12_15_hir_output/README.md)
