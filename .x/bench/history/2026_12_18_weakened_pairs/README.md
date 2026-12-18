# Comparing a dependent pair across one unused binder

[Decision 2490](../../../decisions/2490_weakened_pairs.md) records
the scope checks for this shared conversion rule. The
[previous measurements](../2026_12_18_transport_windows/README.md)
left 363 expensive inspections of unprojected transport bases.

## Work on Cubical Woset

Both versions check all 288 definitions of [Simulation.agda](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Relation/Binary/Order/Woset/Simulation.agda).
Root steps exclude imports. The [plain process runs](processes.csv)
include startup, all imports and shutdown. Each process figure is the
median of three fresh runs. Allocation comes from separate instrumented
processes and includes the logging code.

| Metric | Base | Checked | Change |
| --- | ---: | ---: | ---: |
| Root steps | 195,153,834 | 172,676,738 | −11.52% |
| Steps over all 137 modules | 197,050,165 | 174,573,069 | −11.41% |
| Instructions retired | 418,865,868,060 | 366,653,953,691 | −12.47% |
| Process peak RSS in bytes | 972,800,000 | 944,783,360 | −2.88% |
| Diagnostic allocated bytes | 59,701,370,352 | 50,777,839,640 | −14.95% |

### Where the work went

At tokens 11452 and 11570, the two applications of `≺RespectsEquiv`,
692 pairs of lambdas with at least 3,000 opening steps have
`Cubical.Foundations.Equiv.equivΠ` at the head of one body. Opening
both sides accounts for 9,406,382 steps. Their inclusive cost is
55,050,795 steps. Those totals overlap the surrounding conversion.
A parent comparison sees the other closure before a fresh variable
is pushed onto the common environment.

The parent can finish under an extra binder and recur just outside
it in the same inspection. Its pair body has been read back again.
Testing only syntax identity misses this case. Requiring a shift in
every lambda annotation also fails. Quotation retains the original
lambda binder, while a Pi's level expressions follow the substitution.
The successful guard checks this distinction before either opening.

| Work at the two applications | Base | Checked |
| --- | ---: | ---: |
| Total steps | 152,527,554 | 129,729,515 |
| Unprojected base inspections | 2,234,529 | 1,559,458 |
| Exclusive steps in those inspections | 62,371,916 | 46,595,655 |
| Inspections with at least 100,000 exclusive steps | 363 | 93 |
| Exclusive steps in that last group | 52,693,315 | 12,625,724 |

Exclusive steps belong to the innermost measured phase. Membership
of the last group changes with the optimization. Its decline exceeds
the whole-program saving because some inspections cross below the
threshold. Work outside the two applications rises by 320,943 steps.

### Probe limits and retention

Across Woset, 1,500 admissions lead to 382 probes. The two applications
have 161 hits each. The pair is on the left in 184 hits and on the
right in 138. Successful probes spend 1,321,228 steps on syntax,
1,819,438 on captures and 322 on the final hit charge. The 60 misses
spend 538,960 steps. All stop at the syntax limit. The largest input
pair seen at admission reaches 771,678 words, including shared blocks.
The inspection retains at most one additional entry. The independent
transport table still peaks at 1,787,202 reachable words. Its hits
change from 556 to 552 across the check. These reachable counts do
not measure incremental live memory.

| Probe policy | Woset root steps | Woset hits | Polynomial steps including imports | Polynomial hits |
| --- | ---: | ---: | ---: | ---: |
| No weakening check | 195,153,834 | 0 | 103,612,317 | 0 |
| Fixed 8,192 syntax, 16,384 combined | 172,629,298 | 322 | 103,645,085 | 0 |
| Fixed 65,536 syntax, 131,072 combined | 172,834,869 | 360 | 102,663,252 | 4 |
| Based on the previous comparison | 172,676,738 | 322 | 102,663,252 | 4 |

The largest allowance recovers 38 more Woset comparisons. Their
probes cost 2,326,561 steps and the 23 misses cost 1,507,328.
The small allowance makes the polynomial control spend 32,768 extra
steps. Scaling with the cost of the completed read costs 47,440 more
Woset steps than the small allowance. It saves 949,065 polynomial
steps against the original base. The same one-shot policy applies
to both. A separate trial that declined every flexible capture had
only 200 Woset hits and took 182,122,349 steps. Checking a flexible
head's spine and any stored solution recovers the other 122.

## Controls

The [five controls](../2026_12_18_forwarding_metas/README.md#completed-controls)
finish with identical output per input. Steps include every completed
module in each process in the two middle columns.

| Root | Root steps in both | All modules before | All modules after | Instructions | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| hex | 7,236,408 | 19,995,146 | 19,995,146 | −0.024% | −0.024% |
| sn | 2,515,940 | 16,007,330 | 16,007,330 | +0.017% | +0.904% |
| nat | 4,638,570 | 8,395,304 | 8,395,304 | −0.012% | −0.136% |
| join | 122,508 | 11,008,118 | 11,008,118 | −0.022% | +0.353% |
| poly | 33,243 | 103,612,317 | 102,663,252 | −0.980% | −10.362% |

Only the polynomial control admits comparisons. Four of its 16
admissions are reused across two imported modules. Their syntax
checks need 19,646 or 19,710 steps each. The two modules go from
3,444,844 and 3,417,957 steps to 2,970,311 and 2,943,425. The later
30,792,051-step import is unchanged. Median peak RSS moves from
1,356,136,448 to 1,215,610,880 bytes. The process high-water mark does not
locate the saving in a particular module. The previous run's memory
regression motivated keeping this control in the comparison.

## Correctness and reproduction

Use base `b2c333a45568774d1a1872c0e6f5e965b9d27719` and checked
`b6a94565bb061f273900a82b66a37abf0abb77bc`. Follow the
[pinned compiler, Cubical revision, commands and negative control](../2026_12_18_forwarding_metas/README.md#reproduction)
on macOS arm64. Build fresh release trees and use one worker per
process. Run each input in base, checked, checked, base, base,
checked order with 1.4 billion steps for Woset and 100 million for
each control. Independent inputs can overlap on this shared machine.

- The reference, cached, projection and native modes all produce the
  same Woset output. Native finishes at 172,676,738 steps and exits
  with resource status 3 at 172,676,737. Both the checked executable
  and upstream Agda reject the extra proof of `zero ≡ suc zero` at
  line 934, column 27.
- In separate diagnostic trees use the
  [transport recipe](../2026_12_18_transport_windows/README.md#reproduction)
  with its `after.patch` for both trees, including the phase patches.
  Set `SOLVE23=65586 READ28=32768` on Woset and `SOLVE23=0 READ28=32768`
  on the controls. Compare the first eight fields after `point23`.
  All 284 Woset and 640 polynomial samples agree. Use the unmodified
  diagnostic base for allocation.
- Add [the opening probe](openings.patch) to that base for a separate
  run. Filter `open42` on the head above. Sum fields 5 and 6 including
  the tag for opening costs, and field 4 for inclusive work.
- Add [the admission and probe counters](after.patch) to checked.
  `save42` records origin, level, previous cost and reachable input
  words. `check42` records starting fuel, syntax success and cost,
  overall success and capture cost, origin, side and level.
- To repeat the fixed trials, replace the result of `probe_budget`
  by the combined limit and set `capture_reserve` to half that limit.
  Keep the admission threshold at 65,536. For the flexible-capture
  trial use the smaller limits and reject `VFlex` in `scoped`.
