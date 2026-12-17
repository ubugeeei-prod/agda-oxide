# Completed solution scans and nested transport families

[Decision 2367](../../../decisions/2367_woset_components.md) covers
ordinary checking. All builds use the pinned OxCaml 5.4.0+ox release
compiler, macOS arm64, fresh processes, one checking job and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. The comparisons use
module steps, retired instructions, allocated bytes and peak RSS.
Concurrent host activity makes elapsed time a poor discriminator.

The first comparison fixes the member walk at `53011f41`. To replay
it on that revision apply the production diff of the commits below
in order. The joint comparison starts at `c1467bac`, which includes
kernel and retained-call changes. The production files for the first
comparison were checked against the result of applying that diff.
Both comparisons exclude the unrelated path-macro fix in `e2787103`.

| Label | Changes |
| --- | --- |
| base | `53011f41` |
| scans | base plus completed scans from `ab278880` |
| pair | base plus only the renamer change from `0cb7e01b` |
| all | base plus scans, nested lines from `e57ce437` and injected pairs |
| integrated_base | `c1467bac` |
| integrated_all | all three changes on `c1467bac` |

## Completed checks

The [45 runs](controls.csv) use the uninstrumented checker with
100 million steps. All builds agree byte for byte on standard output
and exit successfully. Each cell is the median of three runs.

| Cubical root | Definitions | Integrated base instructions | Integrated all | Change | Peak RSS change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data.Nat.Root | 87 | 18,744,765,415 | 18,798,184,898 | +0.28% | −3.33% |
| HITs.Sn.Multiplication | 113 | 59,839,401,478 | 53,519,339,951 | −10.56% | −2.54% |
| HITs.SmashProduct.Hexagon | 33 | 87,353,120,418 | 81,109,676,508 | −7.15% | −22.14% |

| Root | Base instructions | Scans | All | All vs base | Peak RSS change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Nat | 18,681,060,082 | 18,712,987,618 | 18,700,115,253 | +0.10% | +1.30% |
| Sn | 62,554,490,118 | 62,485,396,411 | 53,173,952,889 | −15.00% | +5.10% |
| Hexagon | 87,073,074,520 | 87,265,147,566 | 80,541,104,107 | −7.50% | −18.00% |

The main instruction reductions appear after the scan change. In an
earlier isolation run on `db465348`, adding only the line change to
the first scan prototype reduced median instructions by 14.93% in Sn
and 7.16% in Hexagon. Small changes do not establish a general speedup.

The [Grove example](../../../../agda-oxide/semantics/elab/datatypes/termination_group_test.ml)
puts a shared argument before a local helper. At height 17 the base
exhausts 3,000 steps but checks at 3,500. The scans build checks at
3,000 in native mode. The combined test checks nine definitions within
3,000 steps in all four ordinary evaluation modes. Agda 2.8.0 also
accepts this source. Recursive variants still require rejection.

## Woset Simulation

An assignment marker counts writes to the solution store, including
writes during trials. It is not a declaration count. At each common
marker compare origin, target, a rolling digest of bounded structural
hashes, meta count, depth, pending count and retractions. These are
diagnostics for a changed route. They do not prove solution equality.
[Selected markers](assignments.csv) include the two costly intervals.
[Process counters](runs.csv) include the diagnostic exit.

| Stop | Build | Remaining steps at marker | Retired instructions | Allocated bytes | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: | ---: |
| 65,433 | pair | 73,200,393 | 1,143,287,266,013 | 172,483,434,824 | 1,195,720,704 |
| 65,433 | all | 82,249,079 | 1,053,797,774,963 | 164,005,417,352 | 955,875,328 |

Base cannot reach this stop in the budget. Enabling only the pair copy
allows a comparison at 144 matching markers. The combined change saves
9,048,686 steps,
7.83% of instructions, 4.92% of allocated bytes and 20.06% of peak RSS
through 65,433. Each prefix has one sample per build.

| Interval | Pair steps | All steps | Pair allocated bytes | All allocated bytes |
| --- | ---: | ---: | ---: | ---: |
| 65,416 to 65,417 | 6,107,270 | 74,728 | 5,683,448,904 | 26,986,088 |
| 65,420 to 65,421 | 3,054,123 | 37,979 | 2,842,001,288 | 13,769,880 |
| 65,413 to 65,433 | 9,173,554 | 124,868 | 8,528,956,016 | 44,261,792 |

The last row includes both earlier intervals. Allocation here is
cumulative traffic. The large difference does not measure live memory.

### Fixed budgets

The full budget runs on base and all match at 124 common markers.
The baseline exhausts 600 million steps at 65,413 assignments. The
candidate gets to 65,500. Through their different stopping points
the probe records 0.12% fewer instructions and 1.94% fewer allocated
bytes on all. The integrated comparison also
matches at its 124 common markers and ends at 65,413 and 65,500.
It uses 0.41% more instructions and allocates 1.74% fewer bytes.
The interval from 65,413 to 65,433 now costs 126,251 steps and
44,271,808 allocated bytes. Neither comparison hits the diagnostic
quotation cap.

The [uninstrumented runs](budgets.csv) also exhaust the budgets
with identical resource diagnostics and exit 3. Simulation gets
600 million steps and Algebra.AbGroup.TensorProduct gets 100 million.
Rows with a single pair of samples are particularly sensitive to
heap layout. Totals cover different amounts of elaboration.

| Root | Builds | Samples each | Instructions | Peak RSS |
| --- | --- | ---: | ---: | ---: |
| Simulation | base to all | 3 | −0.12% | −6.73% |
| Simulation | integrated | 1 | +0.40% | +3.08% |
| TensorProduct | base to all | 1 | −3.22% | −4.25% |
| TensorProduct | integrated | 1 | −2.00% | −2.64% |

Peak RSS is sensitive to the surrounding changes. In an earlier
prototype on `db465348`, the three-run median for Simulation increased
12.01% even though an instrumented comparison showed a 21.64% decrease.
Use the ordinary checker for total memory and the probe to locate work.
No partial check counts toward coverage.

An [exploratory trace](samples.csv) on the earlier prototype uses [sample.patch](sample.patch)
after the probe on `db465348` with both the line and pair changes.
At this stage a private instantiation callback skipped proven calls
in a mixed clause. The later member walk removed the need for that
callback. The trace takes up to 512 frames every four million steps
at assignment count 65,500 and at the quotation markers. The first
step sample is at entry. Of 23 step samples, 22 include
`quote_full_solution` under assignment, 19 include `variable_bound.go`,
15 include `open_record_line` and 13 include `glue_centre`. Both pairs
of quotation markers include `transport_glue` and `abstract_line`.
These are overlapping stack counts. They do not measure exclusive cost.

A [further trial](borrow.patch) on the same prototype found the
next target to be meta 69,898 at level nine. The surrounding line
scope still belonged to solution count 65,493. Borrowing the transport
bound table for this read moved the second 262,144-visit marker from
1,779,735 to 82,378,137 steps remaining. The module still exhausted
600 million steps on the same assignment count and cumulative allocation
increased from 169,161,476,400 to 191,551,458,648 bytes. Leave that
policy experimental. The marker hashes and fuel are specific to each
revision.

## Trials before integration

Use `c741eaf5` with the [pair](../2026_12_17_projected_handlers/pairs.patch)
and [probe](../2026_12_17_projected_handlers/probe.patch) patches. These
runs predate the settlement and exposed-face changes in the baseline.
Apply the following diagnostic patches separately.

* [Fallback](fallback.patch) records six expensive line readbacks.
  Each root is a lambda with six environment slots. The original
  depth limit stops on the bare coordinate at level eight, with 188
  visits left and 34 captures. Five readbacks cost 1,508,148 steps
  each and one costs 1,508,007. Increasing depth from six to eight
  alone hits the limit of 64 captures in all six cases.
* [Cause](cause.patch) reports definition 5,897 after 15,315 visits
  with 34 solutions seen for group 5,896. The last reader before
  the quotation limit is meta 69,812 under seven variables. A trial
  with a second large reachability walk for each solved application
  passes the quotation but spends 8,719,068 extra steps before
  assignment 65,100. The retained implementation reuses the first
  scan and performs no second reachability walk.
* [Longer table lifetime](bounds.patch) gives each ordinary unique
  Cubical quotation a fresh bound table if it cannot reuse one. From
  65,433 to the diagnostic limit the step count falls from 17,093,354
  to 9,794,483, but both runs still hit 1,048,576 recorded quotation
  visits. Retired instructions through the limit fall only from
  1,299,736,877,318 to 1,293,376,624,235. Keep this as a trial.

## Replay

Set `UPSTREAM` to the Cubical checkout. Use these commands in each tree.
For completed controls and TensorProduct change the root and set
`--max-steps 100000000`.

```sh
dune build --profile release -j 4 agda-oxide/bin/ag2o.exe
/usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 600000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Use clean builds for controls and fixed budgets in `budgets.csv`.
For `runs.csv` apply the probe above before building. Set `SOLVE23` to
65433 for the pair prefix and 66000 for the budget runs and earlier
trials. Prefixes deliberately raise the
step exception at the marker. Budget runs reach the natural limit.
All six instrumented runs exit with status 3. Keep the extra diagnostics out of the
instruction comparisons unless explicitly named above.
