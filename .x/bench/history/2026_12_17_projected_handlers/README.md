# Keeping projected quotient handlers in a solution

[Decision 2361](../../../decisions/2361_projected_handlers.md) changes
full-context renaming. The baseline is `0f5bff50` and the candidate adds the
renaming change from `a87abf8a` to that baseline. The committed change
also runs on `e72ac1a5` after integration with the separate retained
call trial work. Measurements use the pinned OxCaml 5.4.0+ox release build
on macOS arm64, one job and fresh processes. The Cubical checkout is
`f92da774dd687f717fd0db4e095768e1b73c7a8f`.

## Woset Simulation

The workload is `Cubical/Relation/Binary/Order/Woset/Simulation.agda`.
Both builds exhaust 600,000,000 module steps. The markers below count
solution assignments, including work during trials. They are neither
a count of completed declarations nor a successful check of the module.

### Same prefix

Stop just after assignment 65,296 in [both runs](runs.csv). At all
seven [recorded points](assignments.csv) from 65,100 to 65,296 the
origin, target, rolling digest, meta count, depth, pending count and
retraction count agree. The digest uses bounded structural hashes and
is only a diagnostic for a changed route through the checker.

| Through 65,296 | Baseline | Candidate |
| --- | ---: | ---: |
| Steps remaining | 89,631,481 | 89,631,411 |
| Allocated bytes | 168,755,734,928 | 168,755,734,944 |
| Retired instructions | 1,175,418,166,867 | 1,175,743,491,645 |
| Peak RSS in bytes | 1,110,769,664 | 1,125,335,040 |

The prefix costs 70 extra steps, 16 extra allocated bytes, 0.028% more
instructions and 1.31% higher peak RSS. Each counter here is a single
run. Differences this small need a larger sample for a timing claim.

### Where the first solution spends its budget

The baseline spends all 89,631,481 remaining steps without returning
from assignment 65,297. Two [quotations](quotations.csv) pass 131,072
visits, one passes 262,144. To locate the caller, record the values on
the renaming stack, keyed by evaluator depth. A diagnostic on
`ce0c1447` had the same seven prefix markers, quotation crossings and
stopping point as the baseline. The last [sample](paths.csv) is already
at visit 23,355,952 to the renamer for meta 69,699.

All 85 samples taken after the initial short trace share the prefix
`Rec.go`, `Rec2.lGO.el`, `rec2.r`, four lambdas, `ΣPathP` and the pair
constructor. 84 continue into `toPathP`, 72 into `isPropIsProp`.
Sampling records a visit after a gap of at least a million steps.
The counts describe the sampled chain, with no estimate of exclusive
time inside any one function.

Keep the two arguments witnessing congruence at the projected call.
They each take 589 charged visits, including the bodies of solved
metas. No quotation reaches the first recorded size in the candidate.
The following intervals use consecutive assignment markers, including
the work to produce the assignment. The bytes are process allocation
deltas between markers.

| Assignment | Target | Handlers | Steps | Allocated bytes |
| ---: | ---: | ---: | ---: | ---: |
| 65,297 | 69,699 | 2 | 4,631 | 1,675,960 |
| 65,303 | 69,695 | 2 | 4,641 | 1,678,360 |
| 65,304 | 69,697 | 2 | 4,630 | 1,675,304 |
| 65,328 | 69,721 | 8 | 18,517 | 6,704,152 |
| 65,367 | 69,762 | 2 | 4,663 | 1,676,376 |

The last pair costs 605 visits each. A point in the environment is a
constructor applied to one bare variable. An earlier trial admitting
only bare variables stopped immediately before this assignment.

### Same budget

[Uninstrumented runs](budget.csv) both report resource exhaustion
with exit status 3. Only compare work under the fixed budget here.
The amount of progress differs.

| Counter | Baseline | Candidate | Change |
| --- | ---: | ---: | ---: |
| Retired instructions | 1,296,354,759,502 | 1,248,387,866,025 | −3.70% |
| Peak RSS in bytes | 2,120,499,200 | 1,301,331,968 | −38.63% |

Separate [instrumented runs](runs.csv) give 196,177,818,824 and
175,664,977,576 allocated bytes respectively (−10.46%). The candidate
reaches assignment 65,413, using 290,912 steps and 43,613,288 allocated
bytes for the 117 assignments after the common prefix. At that point
89,340,499 steps remain. Two equations are pending when the run stops.

At meta 69,812 the [capture probe](handlers.csv) finds a unary
constructor containing a binary constructor with two bare fields. The
copy stops at visit 28. Subsequent [renaming samples](later.csv)
show the same assignment still in progress. The capture descriptions
use constructor ids local to the process and separate slots with a slash.

Repeating the instrumented run after integration on `e72ac1a5`
gives the same 124 assignment samples through 65,413, including
the digests and remaining steps. Process allocation differs by
eight bytes at exit.

## Scaling and controls

[Scale](scaling.csv) the height of a tree computed under a handler in
`Handler.agda`. The function receiving it is stuck on a variable. A
hidden argument has to be inferred from the projected call. Every check
completes with 13 definitions. All four modes give the step counts
below. Allocation in the table is for native evaluation, including the
cost of starting a fresh check.

| Height | Baseline steps | Candidate steps | Baseline bytes | Candidate bytes |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 172 | 180 | 1,430,680 | 1,430,072 |
| 2 | 178 | 180 | 1,432,432 | 1,430,072 |
| 4 | 202 | 180 | 1,439,440 | 1,430,072 |
| 8 | 682 | 180 | 1,579,600 | 1,430,072 |
| 12 | 8,362 | 180 | 3,822,160 | 1,430,072 |
| 16 | 136,877 | 180 | 39,772,808 | 1,430,072 |
| 18 | 557,739 | 180 | 154,591,880 | 1,430,072 |

The first two sizes cost eight and two extra steps. The candidate visits
a constant amount of handler syntax in this family, irrespective of the
height argument. A later request for the actual tree still pays for it.
For a separate family where each doubling adds syntax, the native unit
test checks a copy cost of 5 + 7n steps at n = 12. The bounded copy
falls back when it reaches a limit.

The three [completed Cubical controls](controls.csv) use uninstrumented
builds, 100 million steps, and three fresh processes per cell. Standard
output matched byte for byte with status zero. All three median
instruction counts increased slightly.

| Input under Cubical | Definitions | Baseline median | Candidate median | Change |
| --- | ---: | ---: | ---: | ---: |
| Data/Nat/Root | 87 | 18,758,648,891 | 18,778,254,909 | +0.105% |
| HITs/Sn/Multiplication | 113 | 62,847,454,861 | 62,863,864,892 | +0.026% |
| HITs/SmashProduct/Hexagon | 33 | 87,426,626,401 | 87,464,952,184 | +0.044% |

## Trial on a pair inside an injection

The [pair trial](pairs.patch) on `40693902` allows two constructor
layers, each with one or two fields. The cells must already expose
bare levels at the leaves. Both builds run with [probe.patch](probe.patch).
Use `SOLVE23=66000` and compare [530 million module steps](pairs.csv)
to stay below the quotation cap in both builds. Exit status is 3 for
both. The common assignment markers agree through 65,413.

| At 530 million steps | Retained | Pair trial | Change |
| --- | ---: | ---: | ---: |
| Last assignment | 65,413 | 65,433 | +20 |
| Retired instructions | 1,191,096,136,712 | 1,277,179,399,545 | +7.23% |
| Allocated bytes | 170,240,056,120 | 178,908,531,848 | +5.09% |
| Peak RSS in bytes | 1,139,998,720 | 1,386,168,320 | +21.59% |

A second run at 600 million steps confirms the same prefix. The pair
trial stops at a [quotation](pair_quotations.csv) of 1,048,576 visits
with 63,073,591 steps still available. This is a diagnostic stop.
[Consecutive assignment markers](pair_assignments.csv) separate the
cost of the newly reachable work from that of copying a pair.

| Interval at 600 million | Steps | Allocated bytes |
| --- | ---: | ---: |
| 65,413 to 65,414 | 4,737 | 1,680,880 |
| 65,416 to 65,417 | 6,107,270 | 5,683,448,680 |
| 65,420 to 65,421 | 3,054,123 | 2,842,001,288 |
| 65,433 to quotation cap | 17,093,354 | 4,120,343,072 |

In a separate 600 million step run, apply [sample.patch](sample.patch)
after the other two patches. The [stack samples](samples.csv) report
the presence of each frame within the nearest 48 frames at a module
step, spaced by at least a million steps. After assignment 65,416,
six of six samples include `transport_open_line`. The next three
samples after 65,420 all include `quote_part`. After 65,433, eleven
of seventeen include both `open_record_line` and `variable_bound.go`.
Presence counts overlap. They do not measure exclusive cost.

Keep the pair extension in the archive. It reaches useful new work
but has yet to finish the module within budget. Measure which record
families are reopened and whether their variable bounds survive the
current evaluation scope before widening the production rule.

## Replay

Build each tree with the pinned toolchain. Use `UPSTREAM` for the
Cubical checkout. The uninstrumented runs use the following command.

```sh
dune build --profile release -j 4 agda-oxide/bin/ag2o.exe
/usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 600000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

For [runs](runs.csv) apply [probe.patch](probe.patch) to each clean
tree before building. Use `SOLVE23=65296` for the prefix and
`SOLVE23=66000` for the long run. The prefix deliberately raises the
step exception after saving the marker. The long runs stop naturally.
The diagnostic quotation cap of 1,048,576 visits is never reached.
The patches use process counters in private benchmark builds only.

* For the original stack sample, apply [path.patch](path.patch) and
  the probe to `ce0c1447`. Start the sample series after visit 38.
  The frame columns start at zero for the outer recursor.
* For the candidate captures apply [handlers.patch](handlers.patch)
  with the probe. Use the same long run. Keep this tracing separate
  from the instruction and allocation measurements.
* For scaling use [scaling.patch](scaling.patch) alone on each clean
  tree. Build `agda-oxide/semantics/elab/metas_test.exe` in release
  and run the resulting executable. The `scale23` lines give mode,
  height, module steps and allocated bytes. Agda 2.8.0 also accepts
  the height-14 source as `Handler.agda`.
