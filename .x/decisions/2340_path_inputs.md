# Follow solved inputs before comparing path environments

The [first path source table](2339_path_sources.md) still evaluated
3,774 general applications at the 140th Woset Simulation inspection.
Of those, 3,496 already had the same expression in the table. Searching
64 recent installations instead of four found no additional exact
match. Every environment had 13 cells. A bounded syntax walk exhausted
its budget because the operands pass the whole environment to metas.

## Recover the actual call

Use the current solutions in
[Path_sources](../../agda-oxide/jit/eval/path_sources.ml). For a pair of
saturated meta applications embedded in an ordinary call, check that
each consumes the whole environment as a descending spine and returns
an outer variable directly. Keep the function, width, two ordered slot
numbers and final outer slot. Drop the fresh variable. This specializes
the existing expression evaluator under a fixed TrustedEval inspection.
Different meta IDs can produce the same arguments. Different slot
numbers still miss even if their current values happen to agree.

Only after a costly observation passes the existing guards, inspect
the callee through exactly the corresponding plain bindings. For one
flat function application of at most eight direct or solved reads,
record a mask on the entry. Always include the three surplus arguments.
Decline narrowing for retained calls, demand sites, sealed definitions,
branches, hidden captures, partial solutions and unknown shapes.
Stop at the next function. Compare all outer cells on uncertainty.
A failed check on the original pair keeps the earlier exact key.

Keep the four-entry limit and borrow the existing outer environment
tail. The mask reduces comparisons. It does not release every ignored
cell. Rebuilding the list to select only live cells increased peak RSS
by 2.71% on the long prefix. A two-plan cache increased it by 7.84%.
Computing the body mask on every offer had similar process counts
to computing it once per installation. Choose the latter to bound
analysis work by the number of expensive misses. Keep the original
lookup charge, depth guard, effect witness and current continuation.

## Evidence and limits

The [measurements](../bench/history/2026_12_17_path_inputs/README.md)
show 632 remaining evaluations and 2,671,465 fewer module steps.
Retired instructions fell 0.43%, allocation fell 0.64% and peak RSS
fell 1.72% through the same outer inspection. All 48,550 hits agreed
with replay on the checked values, state and depth peaks. The
[Agda model](../../agda-oxide/jit/eval/path_sources.agda) proves
agreement for reads covered by the mask given the pure factorization.
The native tests exercise the shape checks and fallbacks. Neither
establishes refinement of the full experimental driver.

The [follow-up profile](../bench/history/2026_12_17_path_inputs/intervals.md)
places only 3.68% of module steps inside the selected openings and
their immediate comparisons. In the two largest intervals, partial
application comparisons after the last selected opening account
for 35.37% of the entire prefix. Investigate repeated argument
pairs under those inspections before adding more source shapes.
Matching cost and head alone cannot justify a reuse. Check how much
of the ignored environment remains reachable from live results on
other workloads. Default evaluation and RuntimeJIT remain unchanged.
