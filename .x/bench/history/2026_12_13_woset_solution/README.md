# Woset solution construction and use

Only [the projection test](guard.md) entered the checker. The rest of
this study isolates work in a disposable build of the evaluator.
Every full-file measurement below returned resource status 3.
The original source is Cubical/Relation/Binary/Order/Woset/Simulation.agda
at f92da774dd687f717fd0db4e095768e1b73c7a8f. Use one native worker,
fresh release processes and the pinned OxCaml. See the
[decision](../../../decisions/1004_woset_solution_demand.md) for the
remaining checks.

## 1. Account for retained fields

At 62e743f8, the [original assignment](../2026_12_13_woset_assignment/README.md)
starts after 5,182,138 steps. The first two arguments of the outer Σ
are rigid levels. At both limits the identity renamer is still
inside the third argument, the inner Σ. The final family argument
has not started. The two limits give the following [counts](walk.csv).

| Observed in this assignment | 8M | 20M |
| --- | ---: | ---: |
| Steps | 2,817,862 | 14,817,862 |
| Value entries | 2,154,349 | 11,211,269 |
| Entries without a return yet | 52 | 64 |
| Syntax nodes including heads and eliminations | 4,482,455 | 23,328,699 |
| Opened lambda and Pi bodies | 341,449 | 1,776,570 |
| Record line openings | 34,972 | 184,800 |
| Variable-bound visits | 855,226 | 4,498,553 |
| Steps opening lambda bodies | 2,796,470 | 14,704,074 |
| Steps opening Pi bodies | 21,392 | 113,788 |
| Completed constructor fields held, MB | 92.29 | 505.37 |
| Completed spine prefixes held, MB | 5.16 | 1.82 |
| Estimated syntax, MB | 97.45 | 507.20 |
| Live heap at the limit, MB | 183.74 | 593.23 |
| Live heap after unwind, MB | 86.27 | 86.32 |

Count a term block when its children finish. Estimate words from the
header and fields of each constructor. At a recursive argument, record
the completed prefix held by its caller. Pi domains held a completed
body of 376 bytes at both cuts. The estimate excludes environments and
binder metadata and can count shared constants more than once.
The observed live difference at 20M was 506.91 MB. Use the difference
as a cross-check, not as a separate amount to add. Charge steps to
the innermost operation. At these cuts all charged reduction occurred
during body instantiation. The record and bound counts are nested
observations. No tick is required just to allocate an App.

## 2. Test the demand for syntax

A second walk kept forcing, scope checks, rigid failures, flexible
retries, binder tactics and the native traversal order. It discarded
the output. The target cannot install a placeholder. The 18 small
observations in [profile.patch](profile.patch) compare ordinary
identity renaming with both instrumented walks, including scope
escape, projected and blocked occurrences, levels, solved metas and
rollback. They compare outcome, residual depth and steps. The emitting
walk also compares the term. All 165 cases in the instrumented
unification suite passed at this revision.

With output discarded the live heap fell to 86.38 and 86.51 MB.
Both cuts had exactly the same visits, openings and steps as the
emitting walk. The discard rows report the syntax that would have
been constructed. Total allocation through 20M still reached 9.91 GB.
Do not pay for this traversal twice on a successful solve.

## 3. Measure sharing and try carrying the body

An independent weak sample uses 1,024 buckets of eight slots for
nontrivial values. It records only completed visits by identity and
binder level. At 20M it found 3,620,786 hits among 5,825,799 probes.
There were 1,897,497 live evictions. Completed outer hits covered
8,799,520 steps without counting nested hits twice. A separate 8,192
slot weak closure sample found 1,413,402 matching body identities,
800,707 with different environment identities, and 352,446 live
collisions. A different list identity does not imply different
contents. Sampling does not predict the actual hit rate after reuse
changes visitation order.

The [sharing trials](sharing.csv) reuse completed results only in a
single full inverse. Recent uses the existing rotating table after
4,096 nontrivial entries. Quoted uses the ordinary table with sibling
overflow. Exact also compares matching heads, bodies and environments
up to 96 structural visits. Cost N admits entries after at least N
charged steps. Width W H changes the rotating associativity and the
bounded structural hash input count, with a mixed level. At 20M
Recent retained 392.0 MB and Quoted 407.5 MB. Increasing associativity
or the cost threshold did not clear the assignment. Even the 365.1 MB
hash variant remained at the same meta. These are exploratory cuts.
The replay below includes the representative Recent trial on the
next revision.

## 4. Follow the cost through conversion

Repeat on db30e29e, which includes open transport levels. The same
source address now starts at meta 69116 after 5,269,225 steps.
Stages 5 and 6 include the projection rule from the start of the file,
so their entry point is 5,250,441 steps. The table shows
[observations at 20M](stages.csv). Each row builds on the preceding
trial. Memory is the live heap after forced collection at that cut.

| Stage | Change | Active location | Solved | Pending | Live MB |
| ---: | --- | --- | ---: | ---: | ---: |
| 0 | Ordinary renaming | 694:48, first type | 64,730 | 2 | 595.4 |
| 1 | Share completed reads | 694:48, first type | 64,730 | 2 | 393.6 |
| 2 | Close the first type over captures | 694:48, second type | 64,731 | 2 | 220.5 |
| 3 | Also close the second type | 694:48, applying a solution | 64,734 | 2 | 586.5 |
| 4 | Reuse both on identity applications | 695:40, neutral pruning | 64,734 | 6 | 328.9 |
| 5 | Stop pruning at a projection | 696:52, new full inverse | 64,744 | 16 | 580.2 |
| 6 | Extend the local experiment to later assignments | 697:52, spine comparison | 64,754 | 16 | 92.7 |

The experiment retains a lambda body as syntax and supplies the
captures it reads in de Bruijn order through explicit applications.
A bounded mask scan includes open Pi transport levels. It falls back
on oversized bodies, tactics and unavailable meta solutions. The
first target has a full inverse. The second is under a new variable.
Its six arguments are exactly the ordered prefix. Refuse that
seventh variable and shift variables introduced under further binders.
A diagnostic scan follows syntactic references into case trees and
solutions, with bounded identity slots for visited terms. It checks
for the target and reports other unsolved references. The two scans
saw 529 globals each and 3,180 and 3,174 solved metas. They charged
241,332 and 240,000 steps. Building the compact terms charged no
reduction steps in this example. Scanning, allocation and closure
construction still cost time.

On an exact rigid spine the diagnostic can return the original
right-hand side when the installed solution object still matches.
The [100M events](events.csv) show the first two installations at
5,491,773 and 5,731,774 steps, eight projected equations at token
11797 and the last observed installation at 6,192,041. At 100M
the solved counter had advanced by 24 from entry. The diagnostic
observed 118 identity reuses, no restoration of the solution counter
in the instrumented unifier and 16 pending constraints. The last
sample contained 22 same_spine frames within the 192-frame limit.
This is stack depth at one point, not a call count or time fraction.
The 8M, 20M and 100M cuts all reached 697:52 in Iso.sec. None
establish progress through Iso.ret or isWeaklyExtensional≺.

The [stage patch](stages.patch) is input-specific and deliberately
fails if a root otherwise finishes. It cannot serve as a checker.
The graph scan does not validate arbitrary delayed substitutions
or dynamic dependencies. Later trials can change the meaning of
stored evidence. The measured installations are counterfactual.
No compact representation, special source coordinates, diagnostic
table or observer is used by the production change.

## Replay in disposable checkouts

Use 62e743f8 for profile.patch and db30e29e for stages.patch.
Apply one patch per checkout after the
[assignment observer](../2026_12_13_woset_assignment/observe.patch).
The measured builds also used the agda-oxide/bin hunks of the
[CLI meter](../2026_12_13_evaluator_demand/measurement.patch).
Set UPSTREAM to the checkout above and use absolute patch paths.

```sh
git apply "$OBSERVER"
git apply "$EXPERIMENT"
dune build --profile release agda-oxide/bin/agx.exe
AGX=_build/default/agda-oxide/bin/agx.exe
FILE="$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
WOSET_HEAP=1 WOSET_STAGE=0 "$AGX" check --jobs 1 --eval-mode native --max-steps 8000000 --include "$UPSTREAM" "$FILE"
```

For the first patch repeat with DISCARD=1 or SAMPLE=1 separately
and both step limits. Run the release unify_test.exe under
agda-oxide/semantics/core for the small controls. For the second
patch run WOSET_STAGE values 0 through 6 with 8M and 20M steps,
then stage 6 with 100M. Progress records give event, remaining
fuel, origin, globals, meta count, solved count, pending count,
solution restorations and reuses. Convert remaining fuel to
cumulative steps in the event table.
