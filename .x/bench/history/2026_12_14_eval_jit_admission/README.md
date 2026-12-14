# Pricing new evaluator operations

[Decision](../../../decisions/1284_eval_jit_admission.md) ·
[Library](../../../../agda-oxide/semantics/jit/eval/README.md)

Test the incremental cost of embedding an operation in an EvalJIT body
that already qualifies for compilation. Compare accepting every applicable
leaf, pricing each leaf and keeping the original solved expressions.
Separately test the cost of selecting sites for a standalone batch.

## Calibrate on live inputs

Start with the [previous checker experiment](../2026_12_14_eval_jit_rules/README.md)
on Darwin arm64 and OxCaml 5.4.0+ox in release mode. Pin the processor,
the Cubical checkout and the first recording. Use a fresh checker process
for every timed run. The diagnostic plugin belongs to the checker.
No user program is generated or executed.

In a separate [calibration build](calibrate.patch), append an isolated
function for each selected leaf to the private plugin. At the first
valid call of each containing body take the live environment. Compare
the ordinary solved expression with the guarded native leaf using
copies of the evaluator tables. Check value, depth and fuel. Compare
the incremental operation inside an already selected body. The ordinary
path here binds the slice and evaluates the leaf. The native path
includes the additional guard and a function call. Keep the original
body guard outside both timings. This isolated call approximates an
embedded operation. The compiler can optimize them differently.

The [samples](samples.csv) cover three fresh processes with nine pairs
per site. Alternate the order of the two measurements. Divide process
CPU time for 16,384 calls by that count. Restoring a private evaluator
copy happens before each timed loop. The first input stays fixed within
each loop. Calibration is offline and its cost is excluded from all
subsequent timings. The timed build never recompiles a rejected site
for measurement.

Group paired savings by operation, environment length and number of
residual expressions. Use the lower median of ordinary time minus
guarded time, round down to whole nanoseconds and credit positive
savings only if at least three quarters of the pairs improved. This
threshold is a trial heuristic. The [price table](prices.csv) reports each group's win count,
median paired saving and credit. Three of seven groups qualified, each at 3 ns per hit.
The experiment freezes those three entries in [the driver](admit.patch).
The library has no workload-specific prices or decision thresholds.

Estimate marginal setup from the [earlier rotated runs](../2026_12_14_eval_jit_rules/guard.csv).
Take the differences of the median compile and load times between
the previous small and empty configurations. Divide by 14 and round
up to 4,947,429 ns per leaf. These are process-external elapsed times
combined with per-call CPU savings. The single-worker experiment treats
them as comparable time costs. This uniform estimate cannot distinguish
per-function compiler work, linking noise or code sharing. The fixed
cost of the containing body was already accepted. Price only the
increment in this trial.

## Forecast reuse before emission

The [recording](recording.csv) counts 1,696 entries across 16 eligible
bodies in a window costing 11,463 steps. For a full-slice candidate use
its enclosing body's entry count as eligible hits. The trial assumes
no additional guard misses while the solution stays stable. The
2 ns miss price therefore contributes nothing here. Real guard
failures still fall back. Use the previous trial's batch hits at the
early and eighth markers to estimate 837 or 12,168 future windows,
rounded down and capped by remaining fuel divided by recording cost.
The forecast uses prior runs of this same workload. This measures a
repeat check and does not establish performance on unseen inputs.

| Action | Environment | Residuals | Sites | Visits per window | Credit per hit | First profitable window |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| PathP | 3 | 2 | 2 | 178 | 3 ns | 9,265 |
| PathP | 6 | 1 | 2 | 42 | 3 ns | 39,266 |
| PathP | 12 | 1 | 3 | 13 | 3 ns | 126,858 |
| PathP | 12 | 2 or 3 | 4 | 13 | 0 | — |
| PathP | 16 | 3 | 1 | 13 | 0 | — |
| Transport | 16 | 3 | 2 | 13 | 0 | — |

The long forecast accepts two sites in body 4620. Each predicts a net
saving of 1,550,283 ns. With the short forecast neither qualifies.
The [early controls](smoke.csv) confirm that short pricing emits the
same source digest as the empty index. Long pricing emits identical
source with two registrations and 65,538 registrations. The larger
index adds 65,536 unrelated declarations at argument count eight.
A declined operation keeps the existing solved expression and adds
no guard or operand table to the generated body.

## Check conformance

The [differential run](verify.csv) priced the full directory. It
compared 104,286 sampled outer calls through the eighth retry with the
plan interpreter and generated code on copies of the evaluator tables,
including values, blockers, depth and fuel. The checker returned
ordinary results. The earlier depth and exhaustion checks remained
active. A [reference run, stale witness and missing compiler](fallback.csv)
all gave zero hits. The plan interpreter used the two selected
operations. The [six completed controls](controls.csv) retained their
definition summaries without compiling the target. The timed modes
adopt generated answers under the experimental TrustedEval assumption.

## Measure Woset

Rotate [three configurations](eighth.csv) across three rounds of
`Cubical/Relation/Binary/Order/Woset/Simulation` with one worker and
650,000,000 steps. All stop at the eighth retry with 126,363,142
steps remaining and status 3. This is a forced resource diagnostic.
Woset remains incomplete. Compare identical progress and batch
entries, including 20,637,792 hits on the 16 bodies. The leaf count
measures separate operations inside these bodies.

Report medians. Wall time includes process exit, compilation, loading
and a forced final collection. Parent CPU and cumulative managed
allocation stop at the marker before collection. They exclude compiler
child costs. The [warm interval](splits.csv) subtracts CPU at the
later marker from CPU at return eight. Live bytes measure managed
memory after collection with the checker reachable.

| Extra leaves | Wall s | CPU s | Warm CPU s | Allocated bytes | Live bytes | Source bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| None | 144.036 | 83.131 | 53.017 | 171,934,113,632 | 775,020,408 | 14,445 |
| All 14 | 132.310 | 92.153 | 58.093 | 171,347,831,152 | 775,028,856 | 18,235 |
| Priced 2 | 115.736 | 69.874 | 43.062 | 171,642,954,104 | 775,021,624 | 14,989 |

Pricing cut generated source by 17.80% relative to all 14 operations.
The native artifact fell only from 72,648 to 72,520 bytes. Pricing
saved 291,159,528 allocated bytes against no extra leaves but gave up
295,122,952 bytes of savings compared with all 14. The policy prices
time and has no explicit allocation objective.

The wall medians are particularly unreliable. The same configuration
ranged from 59.760 to 185.834 seconds. Within each round the priced
variant changed wall time relative to all 14 by −1.40%, +40.45% and
−29.15%. Parent CPU time also changed direction. Compilation plus
loading ranged from 0.991 to 1.686 s for the priced variant alone.
The predicted margin of about 3.1 ms for both leaves is much smaller
than this variation. These measurements establish no whole-check
speedup. Keep the raw slow samples from the shared host.

## Check the reuse forecast on later inputs

The [separate observation build](live.patch) counts calls to the one
body containing the two accepted leaves. Starting at visit 32,768,
sample every 32,768th call up to 128 pairs of sites. Use each live
environment for 65,536 ordinary and 65,536 guarded calls per leaf
on private tables, alternating measurement order. Compare results and
budgets first. The extra functions and observations change the plugin
and the cost of this run. Exclude it from the end-to-end timings.

The [counting run](live.csv) found 2,022,069 visits to each accepted
operation, 6.64% below the forecast of 2,165,904. Across the
[later inputs](later.csv), the first leaf won 47 of 61 pairs and the
second won 57. Their median paired savings were 2.5635 and 3.7537 ns.
Multiplying these medians by actual visits and subtracting the estimated
setup gives margins of 0.236 and 2.643 ms. The combined estimate of
2.879 ms is close to the 3.101 ms prediction. This sensitivity check
on the same input cannot establish a whole-process time difference.
The first margin is small enough that rounding its later median down
to 2 ns would change the decision.

## Select and install standalone code

Reuse the [previous synthetic fixture](../2026_12_14_eval_jit_rules/active.patch)
with 512 distinct observed solutions. The [new driver](compact.patch)
gives each candidate eight future windows, a five-unit hit saving,
a four-unit miss penalty and 64 units of setup. These are synthetic
inputs for controlling selection, independent of the fitted prices.

In the sparse case 64 interleaved sites each have eight hits and one
miss per window. Some rejected sites have four hits and three misses,
which pay setup exactly. Other rejected sites have one hit. Generate
a compact table for the resulting 64 offers. Scatter its functions
back to the input positions. For each of two open inputs run every
site with its solution first present and then cleared. Require equal
values, depth and step use against ordinary evaluation.
[Counts](check_sites.csv) cover 128 native hits, 128 stale misses
and 1,792 uninstalled calls.

Compare the original selector that ranks every offer with the revised
selector on the same immutable inputs in one binary. Check the selected
indices against each other and the emitter before timing. Take the
median of [ten rounds](selection.csv), reversing the order in alternate
rounds. Each timed sample covers 128 selections. Include the returned
index array, division of the fixed cost across gains and all sorting.
The inputs already contain the offers. Timing excludes profile fitting,
emission, compilation and execution.

| Workload | Selected / limit | Rank all µs | Revised µs | Rank all bytes | Revised bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| All unprofitable | 0 / 512 | 39.504 | 0.281 | 20,521 | 1 |
| Sparse | 64 / 512 | 40.160 | 0.625 | 23,401 | 537 |
| Cannot cover fixed cost | 0 / 512 | 41.625 | 0.289 | 19,105 | 1 |
| Full batch | 512 / 512 | 72.496 | 1.824 | 42,161 | 4,121 |
| Full competition | 64 / 64 | 42.000 | 39.805 | 22,009 | 22,009 |

Show time and allocated bytes per selection. Both early refusals
allocated 80 bytes per timed loop including counter reads. Rounding
80 / 128 gives one byte per call. The largest improvements come
from avoiding sorting when no ranking is needed. With all 512 offers
competing for 64 slots, the sort remains and allocation is unchanged.

## Replay

Set `HERE` to this history directory's absolute path and use a disposable
checkout of `0ae0b77afd95fcf6a304264c119b098e4deba52e` with the
pinned switch active and `OPAM_SWITCH_PREFIX` set. Set `UPSTREAM` to
Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f` and `FIXTURES`
to the original absolute `.x/fixtures/git` directory as in the previous
trial. The calibration used the moved library before adding the cost
model. Recomputing prices can change the estimates. The admission
run uses the frozen prices to isolate selection.

```sh
ROOT="$HERE/../../../.."
PREV="$HERE/../2026_12_14_eval_jit_rules"
git -C "$ROOT" archive d1d69d74 agda-oxide/semantics/jit/eval | tar -xf -
git apply "$HERE/../2026_12_14_eval_jit_paths/trial.patch"
git apply "$PREV/integration.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe initial.exe
ocamlopt -I +unix unix.cmxa measure.ml -o measure
./measure ./initial.exe guard 1 verify >initial.csv 2>recording.csv
git apply "$HERE/calibrate.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe calibrate.exe
ocamlopt -I +unix unix.cmxa measure.ml -o measure
./measure ./calibrate.exe guard 3 small >calibration.csv 2>samples.csv
ocamlopt fit.ml -o fit
./fit <samples.csv >prices.csv
git apply -R "$HERE/calibrate.patch"
git -C "$ROOT" archive 533600d3 agda-oxide/semantics/jit/eval | tar -xf -
git apply "$HERE/admit.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe priced.exe
ocamlopt -I +unix unix.cmxa measure.ml -o measure
./measure ./priced.exe guard 1 priced,early,empty,small,priced_large >smoke.csv
./measure ./priced.exe eighth 1 verify >verify.csv
./measure ./priced.exe guard 1 reference,stale,broken,trusted_plan >fallback.csv
./measure ./priced.exe controls 1 base,priced >controls.csv
MARKERS=1 ./measure ./priced.exe eighth 3 priced,small,empty >eighth.csv 2>splits.csv
git -C "$ROOT" archive 7b2d44e6 agda-oxide/semantics/jit/eval | tar -xf -
git apply "$HERE/live.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe live.exe
ocamlopt -I +unix unix.cmxa measure.ml -o measure
./measure ./live.exe eighth 1 priced >live.csv 2>later.csv
git apply -R "$HERE/live.patch"
git apply "$PREV/active.patch"
git apply "$HERE/compact.patch"
dune build --root . --profile release active/price.exe active/check_sites.exe
_build/default/active/check_sites.exe >check_sites.csv
_build/default/active/price.exe measure >selection.csv
```
