# Woset conversion under ↓Decreasing

The [solution experiment](../2026_12_13_woset_solution/README.md)
reached line 697 of Cubical/Relation/Binary/Order/Woset/Simulation.agda
inside Iso.sec. Here we follow one invocation of Unify.unify at
`↓Decreasing A (Iso.inv is p)`. A read-only test of a partial
application succeeds, then solving walks its arguments again. Both
walks recursively request more read-only tests. This repeats even
with the same number of solutions and pending equations.

## Where the experiment starts

Use Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f and one native
worker on Darwin arm64 with OxCaml 5.4.0+ox. Distinguish two builds.

* At 14b8bc83 with only the [assignment observer](../2026_12_13_woset_assignment/observe.patch),
  the first type assignment on line 694 starts after 5,487,110 steps.
  At 8M and 20M the checker remains at 694:48 with 64,730 solutions.
  The live heap at exhaustion is 169,938,912 and 553,999,136 bytes
  respectively. Both runs exit with resource status 3.
* On db30e29e, stage 6 also changes the representation and use of
  solutions. It starts this conversion after 6,203,691 steps at
  token 11825 with 5,842 globals, 69,149 metas, 64,754 solutions
  and 16 pending equations. All results below concern this build.
  At 8M, 20M and 100M the observer alone reproduced the stage 6
  source location, depth and progress counters. The control with a
  1B step budget also ran out of fuel within the conversion.

The diagnostic stops even when the conversion returns successfully.
It cannot check the module. No variant establishes the validity of
the earlier assignments, Iso.sec, Iso.ret or the enclosing definition.
See the [decision](../../../decisions/1006_woset_conversion.md).

## Where the steps go

Count every same_spine call as a read. Count the subsequent solving
walk of a partial application as a replay. Nest these scopes and
subtract all direct child scopes to get exclusive steps. The
[phase totals](phases.csv) include the unfinished suffix only up
to exhaustion. At 100M the accounting balances exactly.

| Scope | Calls | Success | Mismatch | Interrupted | Exclusive steps |
| --- | ---: | ---: | ---: | ---: | ---: |
| Read | 660,582 | 660,560 | 0 | 22 | 93,762,661 |
| Replay | 45 | 41 | 0 | 4 | 33,337 |
| Outside both | | | | | 311 |
| Whole window | | | | | 93,796,309 |

Counting a child in every parent gives 884,881,675 inclusive read
steps. The outermost replays contain 67,084,361 steps, mostly
nested reads. Adding either figure to exclusive work would count
the same steps multiple times.

The [selected frames](frames.csv) identify the first expensive read
at 6,206,390 cumulative steps. Number application arguments from one
in source order. The last two value tags on this path are 2 for a
definition, 4 for a constructor and 5 for a lambda.

| Read frame | Head | Largest argument | Argument steps | Frame steps |
| ---: | --- | ---: | ---: | ---: |
| 46 | Foundations.Equiv.equivΠCod-snd-equiv-proof-fst-fst | 8 | 26,696,345 | 26,710,805 |
| 48 | Functions.Implicit.isom-fun | 5 | 26,693,566 | 26,696,344 |
| 49 | Foundations.Equiv.equivImplicitΠCod-snd-equiv-proof-fst-fst | 7 | 26,650,880 | 26,693,565 |

There is no first failing spine argument in the observed prefix.
The first local mismatch occurs below argument 8 of Prelude.funExt
at relative step 26,695,658, comparing rigid levels 18 and 15.
The enclosing read succeeds. Preserve the local fallback.

Replay of frame 46 begins at 32,917,195 cumulative steps. In the
1B run it costs 284,464,267 steps, including 284,448,427 in argument
8. The [first three visits](repetition.csv) have binder level 9
and runtime depths 13, 14 and 13. They reach the same head and pay
the same replay cost. At 1B the active outer read has changed to
argument 6 of BinaryRelation.InducedRelation, head 3699.

## What recurs

The [weak history](history.csv) keeps up to eight entries in each
of 4,096 buckets per kind. Search only after the outer physical
identity test for values. Remember ordered operands of successful
reads at the same binder level. For whole spines also require the
same head. Count a completed match once for its whole subtree,
replacing any matched descendants. Retain completed children if the
parent is interrupted. Each row measures its own coverage, and the
rows overlap. Collection can change weak matches.

| Key at 100M | Probes | Completed matches | Steps covered |
| --- | ---: | ---: | ---: |
| Physical value pair | 13,088,313 | 7,840,022 | 92,247,826 |
| Physical spine pair | 660,582 | 435,923 | 70,409,146 |
| Closure bodies and selected captures | 3,170,196 | 2,578,513 | 92,184,411 |

With an admission minimum of 4,096 steps the physical value pairs
still cover 92,000,550 steps with just 23,581 completed matches.
These are observations on the unmodified walk. Skipping a subtree
also changes which entries can be learned or evicted there.

The [lambda counts](openings.csv) answer a different question.
Comparing two distinct lambdas accounts for 69,670,128 exclusive
steps out of 93,796,309. Among 3,170,196 such comparisons, 2,447,210
have the same body object, none share the environment list and
1,387,431 agree by identity on the slots read. Allowing fresh bare
rigids at equal levels raises this to 1,737,885. Successful aligned
comparisons cover only 10,748,640 steps. Most exclusive lambda work
is in the body-only class. Eval.closure_slots examines at most 64
syntax nodes and includes open transport levels. Unknown masks give
no new evidence. The closure history compares each side with its
own earlier operand. Neither body identity nor the mask is used to
skip a comparison.

## Try reuse inside this one conversion

The [variants](variants.csv) use a strong ring of the same capacity.
Hashing selects a bucket. A hit requires both physical identities in
order, the binder level and the same mode. The spine variant checks
the head too. A value hit still ticks and enters one depth frame.
A spine hit pays one tick. The read and solving keys in the combined
trial compete for the same slots. Only successful returns can enter.
Check the solution count, restoration count, meta extent, pending list
identity, rewrite context, inversion depth, origin and global count
against entry. Refuse publication across any observed call to reuse
erased evidence, assign, postpone or solve.

| Reuse | First read | First replay | Whole conversion |
| --- | ---: | ---: | ---: |
| None | 26,710,805 | 284,464,267 | Cut at 993,796,309 |
| Read spines | 15,442,155 | 69,415,734 | Cut at 93,796,309 |
| Read value pairs | 687,681 | 39,065,093 | 1,475,032,453 |
| Both modes, require equal runtime depth | 3,803,831 | 19,767,469 | 691,240,482 |
| Both modes, allow different runtime depths | 687,681 | 3,120,584 | 51,871,157 |

The first two rows are lower bounds on total work. With just read
value pairs, 994,681,044 exclusive steps move into solving replays.
With just solving pairs the first replay is still active at 100M.
The two modes depend on one another. The corresponding 128-step
filter actually **raises** the first replay cost for read pairs
alone to 50,517,780.

In all seven completed configurations the comparison returns at
depth zero with 43 outer reads and 43 outer replays. All 111 visits
to reuse_erased_evidence occur under argument 4 of Univalence.ua.
There are no observed calls to assign, solve or postpone and no
observed restoration. The pending list still has the same identity.
Stage 6 solution reuse counts vary from 634 to 1,030. These checks
cannot establish full equivalence of the resulting states. The
control never completed the whole conversion at the tested limits.

## Which results to retain

Repeat with both modes and unrestricted runtime depth. The
[three rounds](retention.csv) use fresh processes in different
orders. The steps and hit counts repeat exactly. Median process CPU
and total allocated bytes include import, instrumentation, table
setup, use and the deliberate diagnostic exit. Other development
ran concurrently. Allocation is cumulative, distinct from live heap.

| Admission | Window steps | Hits | Inserts | CPU s | Allocated GB |
| --- | ---: | ---: | ---: | ---: | ---: |
| All successes eligible | 51,871,157 | 454,645 | 1,018,779 | 5.407 | 23.15 |
| Protect entries costing at least 128 | 39,713,440 | 352,152 | 603,684 | 4.321 | 18.28 |
| At least 128 | 26,052,392 | 9,614 | 37,828 | 3.120 | 13.20 |
| At least 1,024 | 27,820,396 | 5,316 | 17,518 | 3.285 | 14.16 |
| At least 4,096 | 31,991,401 | 3,014 | 10,408 | 3.631 | 15.86 |

In the first row, entries costing under 128 displaced entries costing
at least 128 on 17,014 occasions, including 6,717 victims costing
at least 4,096. The second row declines just such replacements and
advances the cursor. The third row also avoids inserting cheap
successes into other slots. It has the least work of these trials.
A threshold changes the later walk and the measured cost of later
entries. This input cannot choose a general threshold.

The two [largest remaining heads](heads.csv) after the 128-step
filter account for 17,178,090 of 26,052,392 exclusive steps.
These are Foundations.Equiv.equivImplicitΠCod-fst and
Foundations.Equiv.isom-fun. This identifies the enclosing argument
walks. It does not isolate the cost of unfolding either definition.

## Reproduce the measurements

Use a disposable checkout of db30e29e. Set H to the absolute path
of the history directory containing this and the earlier studies,
and UPSTREAM to the pinned Cubical checkout. Apply the patches in
order. Start without the optional environment variables set.

```sh
git apply "$H/2026_12_13_woset_assignment/observe.patch"
git apply "$H/2026_12_13_woset_solution/stages.patch"
git apply --include='agda-oxide/bin/*' "$H/2026_12_13_evaluator_demand/measurement.patch"
git apply "$H/2026_12_13_woset_spines/spines.patch"
dune build --profile release agda-oxide/bin/agx.exe
AGX=_build/default/agda-oxide/bin/agx.exe
FILE="$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
WOSET_STAGE=6 "$AGX" check --jobs 1 --eval-mode native --max-steps 100000000 --include "$UPSTREAM" "$FILE"
WOSET_STAGE=6 WOSET_REUSE=both KEEP_STEPS=128 "$AGX" check --jobs 1 --eval-mode native --max-steps 100000000 --include "$UPSTREAM" "$FILE"
```

* Leave WOSET_REUSE unset for the control. SAMPLE=1 enables weak
  histories without reuse. Repeat the limits in phases.csv and
  history.csv. Omit spines.patch to reproduce the stage 6 cuts.
* Set WOSET_REUSE to spine, pair, solve or both for the corresponding
  row of variants.csv. Set SAME_DEPTH=1 or PROTECT_LARGE=1 only where
  the corresponding flag is 1. KEEP_STEPS defaults to zero.
* The [observer](spines.patch) prints frame and outer start steps
  relative to the conversion. Phase 1 is read and 2 is replay.
  Terminal 2 with resource exit 3 is a cut. Terminal 0 with
  `progress finished` and deliberate internal exit 1 is a returned
  conversion. Terminal 1 would be a mismatch. The final line gives
  process CPU seconds and allocated bytes.
* For the ordinary 14b8bc83 comparison use a separate checkout,
  apply only observe.patch, build the same target and use WOSET_HEAP=1
  without the stage or reuse flags. Measure live bytes at the limit
  before unwinding, as in the [assignment profile](../2026_12_13_woset_assignment/README.md).
