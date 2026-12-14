# Sample Woset callers before a second EvalJIT publication

[Decision 1316](../../../decisions/1316_eval_jit_sampling.md) ·
[Demand interface](../../../../agda-oxide/semantics/jit/eval/demand.mli) ·
[Prior experiment](../2026_12_14_eval_jit_rounds/README.md)

**Finding.** Three paired visits to one pivotal body brought the
forecast 85.5% closer to the previous calibration by weighted absolute
price error. Probing all five winners made that error larger. Keeping
the original prices selected the same five bodies without probe costs.
These results support targeted experiments. They give no evidence that
every check should pay for sampling.

## Keep generation out of calibration

Use the previous private checker, the same sixteen guarded plans and
the same first publication after 4,194,304 hits. Keep a four-window
forecast, a shared operation budget of 218, and the second fee of
548,620,552 instructions. The `steady` control reads the previous
[conditional table](../2026_12_14_eval_jit_rounds/revised.csv). The
other variants read only the [original prices](../2026_12_14_eval_jit_demand/prices.csv).
They require no table specific to the first eight winners.

At 8,567,241 hits, five residual bodies would pay for a second load.
Their combined estimated net after the fee is 363,822,190 instructions.
A single winner matters to this decision if its net gain is at least
that margin. Only 4426 qualifies, with a gain of 393,886,127.
No other winner exceeds 172 million. This test takes a linear pass over
the winners and accounts for the strict fee comparison at equality.

For each nominated body, request three pairs on the next eligible
visits. Use at most eight nominees and 256 residual visits before
the finishing hit. For each pair, run the outer plan twice on copies
of the same guarded evaluator state with fuel capped at 1,024 per run.
Interpret nested plans in one copy. In the other, enable the eight
published bodies. Reverse the order in the middle pair. Exclude replay
from the demand counters. Require agreement on result, steps and depth.
The original activation runs on the original evaluator regardless of
the sample. Only later entries can use a completed publication.

Multiply the prior by the ratio of active to baseline instructions,
cap at the prior and round down. Take the median per body. Charge
the cost of both executions, state copies, comparison and measurement
to the shared fee, including probes of any discarded winners. The
per-pair interval excludes recording the counters and diagnostic
output. The full process totals include both. The survey also consumes
part of the forecast. Both sampled policies publish at hit 8,568,404.
The 1,163 intervening hits include children. Only eligible residual
visits reduce the forecast, up to 257 including the finishing hit.

## Compare prices

Use the prior experiment's conditional prices as a comparison point.
Those prices came from actual native versions of all residual plans on
two earlier inputs. They have measurement noise and input dependence.
A paired probe only observes the interpreted parent's cost. If a child
becomes cheaper but the parent's removable work stays the same, a
proportional discount can be excessive.

| Body | Predicted hits | Prior | Conditional | All | Pivotal |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4426 | 52,592 | 18,082 | 16,302 | 16,469 | 16,469 |
| 481 | 107,268 | 2,491 | 2,495 | 2,298 | 2,491 |
| 484 | 156,896 | 1,446 | 1,446 | 1,446 | 1,446 |
| 4368 | 288,812 | 788 | 778 | 664 | 788 |
| 4367 | 288,812 | 1,010 | 1,002 | 838 | 1,010 |

Both orders of the final run gave these [estimates](costs.csv).
For each body multiply the absolute price difference from the
conditional table by the same forecast hit count. Sum over the five
winners. Compare the models before probe charges and elapsed visits
for this calculation. The [margin table](margins.csv) also shows a
lower bound on each final margin by charging actual pair costs and
deducting the full 257-entry allowance. The fuel limit is looser here.

| Policy | Pairs | Weighted discrepancy | Projected net | Minimum net after sampling |
| --- | ---: | ---: | ---: | ---: |
| Conditional table | 0 | 0 by construction | 265,438,886 | — |
| Prior | 0 | 99,241,448 | 363,822,190 | — |
| All | 15 | 110,204,396 | 172,800,218 | 161,624,929 |
| Pivotal | 3 | 14,410,552 | 278,991,294 | 270,543,094 |

All five stay profitable individually and together. The estimate is
sensitive to the input and counter noise. In the [separate validation](check_probes.csv),
one active call cost more than its baseline. Capping and taking the
median gave 16,552 for 4426.

## Include sampling in the process totals

Fresh macOS arm64 processes run one checker worker each. Sum checker
and compiler instructions reported by `/usr/bin/time -lp`. Emission,
loading, probing and publication occur inside the checker. Allocation
is cumulative checker allocation at the common final marker.
Independent work ran concurrently on this machine.

| Order | Policy | Pair instructions | Pair bytes | Total instructions | Allocated bytes |
| --- | --- | ---: | ---: | ---: | ---: |
| 1 | Pivotal | 7,982,794 | 2,042,304 | 990,017,374,729 | 171,242,021,496 |
| 1 | All | 10,129,266 | 2,707,896 | 990,823,774,407 | 171,242,702,024 |
| 2 | All | 10,736,110 | 2,707,896 | 998,099,553,385 | 171,242,702,072 |
| 2 | Pivotal | 7,982,790 | 2,042,304 | 989,987,583,329 | 171,242,021,488 |
| Control | Conditional table | 0 | 0 | 991,216,674,100 | 171,239,954,496 |

The [paired runs](focus.csv) and [their probes](focus_probes.csv)
show a 21.2–25.6% reduction inside the measured pairs. The large
parent dominates the remaining cost. This saves only 2.1–2.8 million
instructions out of roughly 990 billion. The observed changes in
process totals are much larger. They cannot establish a speedup of
that size from the probes. The [conditional control](check.csv)
allocates about 2.07 MB less than the pivotal policy.

The [pilot](pilot.patch) tested only the all-winner design before
adding the pivotal filter. Against the conditional table,
[paired totals](paired.csv) changed by −0.119% and +0.013% and added
about 2.75 MB. See [pilot probes](probes.csv). The [prior control](controls.csv)
needed no replay to select the same batch. A cap of four nominees
excluded the five-body proposal. That
control retained the first eight and allocated 171,514,898,480 bytes.
The [short prefix](short.csv) ended after six reviews with no
publication or sampling.

## Bound and validate the work

The [synthetic loop](work.csv) compared 16 and 512 original slots.
For 4,194,304 visits outside the sole nomination, the two loops
counted 234,942,995 and 234,929,727 instructions with 80 bytes of
meter overhead each. The complete loops include creating both
trackers, two 1,024-entry recordings, selection, simulated pairs and
confirmation for each of 512 iterations. They exclude evaluator
copies and real replays. With 511 equal winners and a fee of one, no
single winner is pivotal. The full loop used 598 million instructions
under the pivotal policy versus 1,136 million probing all winners.
With just one winner both paths take three pairs and the extra
margin calculation adds work. This loop checks scaling of the
controller only.

The [validation driver](validation.csv) checked 15,390 entries against
ordinary evaluation. Failure of the second compiler retained all
eight prior slots through 14,199 comparisons. A zero-fuel trial
aborted sampling after one pair request and kept the first publication.
See [validation probes](validation_probes.csv). The final pivotal
[check](check.csv) also passed 15,390 comparisons. The first and
second generated source digests agree across successful variants.

The short and long Woset Simulation prefixes deliberately end with
resource exhaustion and exit status 3. The short run consumes
43,265,742 steps with 1,420,215 hits. The long one consumes
523,636,858 steps with 20,637,792 hits and matches all eight retries.
Both have 19 misses. The private TrustedEval experiment establishes
neither whole-module success nor a proof of native refinement.

## Reproduce

Use a disposable empty directory outside any Git tree on macOS with
instruction counters, the pinned OxCaml 5.4.0+ox switch and
`OPAM_SWITCH_PREFIX` set. Set `SAMPLE` to the absolute path of this
directory in the project checkout and `UPSTREAM` to
[Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f).
The [private checker](trial.patch) compiles and loads code. The
[diagnostics](inspect.patch) use the previous validation census
only for offline analysis. Regenerated instruction counts can vary.

```sh
HERE="$SAMPLE/../2026_12_14_eval_jit_demand"
ROUNDS="$SAMPLE/../2026_12_14_eval_jit_rounds"
git -C "$HERE/../../../.." archive 0ae0b77afd95fcf6a304264c119b098e4deba52e | tar -xf -
ROOT="$HERE/../../../.."
BATCH="$HERE/../2026_12_14_eval_jit_batch"
PREVIOUS="$HERE/../2026_12_14_eval_jit_reuse"
git -C "$ROOT" archive 49b05018 agda-oxide/semantics/jit/eval | tar -xf -
git apply "$HERE/../2026_12_14_eval_jit_paths/trial.patch"
git apply "$HERE/../2026_12_14_eval_jit_rules/integration.patch"
git apply "$HERE/../2026_12_14_eval_jit_schedules/woset.patch"
git apply "$PREVIOUS/shared.patch"
git apply "$PREVIOUS/admit.patch"
git apply "$HERE/../2026_12_14_eval_jit_successor/trial.patch"
git apply "$BATCH/meter.patch"
git -C "$ROOT" archive 3eb59d4a agda-oxide/semantics/jit/eval | tar -xf -
git apply "$BATCH/prices.patch"
git apply "$BATCH/controls.patch"
git -C "$ROOT" archive 85a123cb agda-oxide/semantics/jit/eval | tar -xf -
git apply "$HERE/online.patch"
cp "$HERE/prices.csv" prices.csv
git apply "$HERE/recheck.patch"
git -C "$ROOT" archive e1f1064306374ee0b205e80cac05bced7b6e77bc agda-oxide/semantics/jit/eval | tar -xf -
git apply "$ROUNDS/rounds.patch"
cp "$ROUNDS/revised.csv" revised.csv
git apply "$ROUNDS/validate.patch"
git -C "$ROOT" archive 9aa3c04badaa205d4bb19217a6f8fe9f51e4b396 agda-oxide/semantics/jit/eval | tar -xf -
git apply "$SAMPLE/trial.patch"
git apply "$SAMPLE/pilot.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe sampling.exe
ocamlopt -I +unix unix.cmxa counts.ml -o retire
./retire eighth 2 steady,sample >paired.csv 2>probes.csv
./retire eighth 1 audit,fail2,dry >validation.csv 2>validation_probes.csv
./retire guard 1 steady,sample >short.csv 2>short_probes.csv
./retire eighth 1 prior,shortlist >controls.csv 2>control_probes.csv

git apply -R "$SAMPLE/pilot.patch"
git apply "$SAMPLE/inspect.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe inspection/work.exe
cp _build/default/agda-oxide/bin/agx.exe focus.exe
ocamlopt -I +unix unix.cmxa counts.ml -o focused
./focused eighth 2 pivotal,sample >focus.csv 2>focus_probes.csv
./focused eighth 1 steady,check_one >check.csv 2>check_probes.csv
_build/default/inspection/work.exe >work.csv
ocamlopt compare.ml -o compare
./compare "$ROUNDS/census.csv" >margins.csv 2>costs.csv
```
