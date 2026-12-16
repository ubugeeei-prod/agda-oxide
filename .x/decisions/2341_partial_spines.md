# Reuse partial application comparisons within a single inspection

The [previous profile](2340_path_inputs.md) found two expensive
comparisons of partial applications between path openings. The
right inputs first disagreed on separately allocated copies of
the same natural literal. Comparing those literals by value left
the number of module steps unchanged. The two outer `ΣPathP` calls
were solving. Their `toPathP` reads ran in distinct inspections.
A bounded sample of expensive nested comparisons exposed 636 pairs
repeated within a single inspection. Many of the repeats came from
deeper calls.

## Keep the evidence with the reader

Use [Partial_spines](../../agda-oxide/jit/eval/partial_spines.mli)
in the experimental EvalJIT driver. Observe the actual cost of
comparing the two argument lists after existing specializations.
Reuse success only in the same read-only inspection, with the same
definition, level, two ordered graphs and interpretation. A replay
request, effects, changed definitions or solutions, or an unknown
input makes the observation ineligible. Let the ordinary checker
handle solving, failures, newly exposed arguments and continuations.
Keep the installed checker, common graph equality and RuntimeJIT
unchanged.

Charge both graph probes and the lookup. Keep the observed fuel
requirement and translate the depth margin to the current caller.
Requiring the same or a shallower caller would have reduced the
potential saving in the sample from 117.8 million to 17.3 million
steps. The [Agda model](../../agda-oxide/jit/eval/partial_spines.agda)
assumes that the ordered inputs determine the read under a fixed
interpretation. The concrete graph check, effect witness and resource
guards remain TrustedEval obligations under §14.7 of the dependent
JIT language specification v0.1.

## Evidence and open questions

The [trials](../bench/history/2026_12_17_partial_spines/README.md)
support a 65,536-step admission threshold and 512 steps per side.
A 4,096-step threshold caused over three million pair probes.
Use four entries per bucket. Larger buckets retained more roots for
little additional work saved. Exclude observations with a changed
effect counter even though the exploratory version saved more steps.

At the 140th Woset Simulation inspection, the guarded table saved
156,021,488 steps, 24.41% of retired instructions and 26.99% of
cumulative allocation. All 2,045 hits agreed with independent
re-execution on the checked outcomes. These are prefix measurements.
At 600 million steps both versions exhausted the budget.

Median peak RSS grew by 39,288,832 bytes. The entry limit bounds
the number of retained spines, but a single closure may still retain
a large graph. Measure reachability and the loss of reuse from weak
references before extending retention. Inspections 90–91 and
130–131 still account for 35.64% of the steps. Identify the remaining
reads in those intervals with the guarded table active before
changing the matching budget or crossing any inspection boundary.
