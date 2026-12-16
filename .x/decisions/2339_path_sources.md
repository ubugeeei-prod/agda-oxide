# Reuse a costly path before constructing its arguments

The [previous rule](2288_path_lifetime.md) reuses cases and projections
inside an opening. It still pays to build their inputs. In Woset
Simulation a repeated constructor argument accounts for 39.5 million
ticks in a 600M-step prefix. Even a bounded comparison through live
closure captures found no repeated environment for that argument.
Searching the final graph cannot justify omitting the computation.

## Start at the producer

Let a private TrustedEval inspection own
[Path_sources](../../agda-oxide/jit/eval/path_sources.mli). When the
interval point has no selected endpoint, intercept just the path that
the existing projected-family dispatch selected. Learn from the
first costly evaluation. Resume the force and all consumers at
the current point. Do not reuse the conversion verdict.

Keep only four reads for `((r.f x y).g z)` plus the two field and
projection pairs. Compare the read values in order even when their
positions change. For other applications require the same term object
and complete ready environments. Compare values physically except
for bare rigid variables at the same level. Limit each walk to
32 cells. Four slots per kind matched eight in the capacity trial.
No lookup scans syntax trees, value graphs or the set of other rules.

The inspection fixes definitions, rewrites, primitives and evaluator
state. Require the same owner, modes, solution epoch, retraction
count, signature and table sizes. The driver isolates one depth mark
and accounts separately for bound scratch and record-line misses.
Reading an existing line, consulting a solution instance or observing
any unclassified effect vetoes publication. Discard the table at
inspection exit. Exceptions clear it and propagate once.

## Charge observed work carefully

Using an observed cost as an exact future debit failed on 3,608 of
5,311 replays. Following [solution instances](2290_solution_instances.md),
require at least 256 ticks on installation and charge a hit one step.
Keep the original cost and relative peak as entry guards. A miss runs
the ordinary expression once with the current limits. A hit can alter
how far a fixed budget reaches. Keep activation in the private driver
until the intended resource contract and the effect checks are settled.

## Evidence and open questions

In the [matched prefix](../bench/history/2026_12_17_argument_cost/README.md),
45,408 hits skipped argument construction out of 49,818 selected
openings. Individual replays agreed on the source values, selected
state and peaks. At inspection 140, median instructions fell 3.75%,
allocation fell 6.26% and peak RSS fell 2.26%. The current module
used 34,697,046 fewer steps, including displaced case and projection
hits. Three completed controls had no offers and changed instructions
by at most 0.05%. Simulation still reached the 600M limit.

The [Agda law](../../agda-oxide/jit/eval/path_sources.agda) assumes
fixed pure operations. The experimental driver supplies a dynamic
witness. Establish whether the remaining application misses can
safely use fewer captures, how much of each value graph the eight
roots retain, and whether the same rule pays on other families.
Leave default evaluation and RuntimeJIT unchanged.
