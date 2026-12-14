# Scaling an EvalJIT rule index

[Decision](../../../decisions/1283_eval_jit_rules.md) ·
[Library](../../../../agda-oxide/semantics/jit/eval/README.md)

Use Darwin arm64 and OxCaml 5.4.0+ox in release mode. Compare a compiler
with two Cubical registrations against the same compiler with another
65,536 registrations. The extra entries cover every supported head at
arity eight. They use the neutral action and exercise full occupancy
of the head directory. They admit no additional site on this workload.
This measures registration pressure. A separate workload exercises
up to 512 active sites, including repeated instruction sequences.

## Separate preparation from execution

[Packed pages](index.csv) and an [option array per page](option.csv)
use identical head and arity keys. Each of nine rounds builds a fresh
index for each size, with the order reversed on even rounds. The table
shows medians. Setup includes allocation of the directory and all
populated pages. Lookup and guard each execute ten million alternating
hits and misses at the same site. The guard uses a previously prepared
plan. Both loops and their callees must pass the zero-allocation checker.

| Rules | Representation | Setup bytes | Setup µs | Lookup ms | Guard ms |
| ---: | --- | ---: | ---: | ---: | ---: |
| 2 | Options | 12,416 | 2 | 15.976 | 19.155 |
| 2 | Bytes | 8,824 | 6 | 22.919 | 19.234 |
| 66 | Bytes | 8,824 | 7 | 23.515 | 19.147 |
| 4,098 | Bytes | 42,088 | 19 | 23.143 | 19.280 |
| 65,538 | Options | 5,259,384 | 1,434 | 16.219 | 19.204 |
| 65,538 | Bytes | 548,968 | 205 | 21.901 | 19.345 |

Use the byte pages. At the largest size a compiler lookup costs about
0.57 ns more than an option lookup. The total registration allocation
falls 89.56%. Both registration and lookup end before repeated
evaluation. The time to construct a tiny index approaches timer resolution.

## Apply the new rules to Woset

Start from the [previous trial](../2026_12_14_eval_jit_paths/README.md)
at processor revision `0ae0b77afd95fcf6a304264c119b098e4deba52e`.
Keep its selection, 16-body limit, 512-operation limit and explicit
TrustedEval timing modes. Add an action when a solved leaf exposes an
eligible application. The trigger, first observation and report markers
are diagnostics for this revision. The new index is discarded after
preparation. Compiling other rules never adds a dispatch to these
generated calls.

Compare the previous plan with the new index empty, two registered
heads and a full directory. The [early marker](guard.csv) covers
43,265,742 steps. Early times use medians of three rotated
rounds. The [long runs](eighth.csv) reach return eight with 126,363,142 of
650,000,000 steps left. Start with the small, large and empty variants.
Add [two more pairs](repeat.csv) alternating the order. The long columns
use one observation for the empty index and medians of three for each
populated index. Include compiling, loading, final collection and process
exit in wall time. Measure cumulative managed allocation and process CPU
at the return, before collection. The heap measurement follows a full
major collection with the checker reachable. Compiler child allocation
and CPU are outside the parent counters.

| Rules | Early wall s | Early CPU s | Long wall s | Long CPU s | Long allocated bytes | Long live bytes |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 5.736 | 4.869 | 67.238 | 63.318 | 171,934,108,952 | 775,020,000 |
| 2 | 5.836 | 4.889 | 58.008 | 55.137 | 171,347,826,664 | 775,028,448 |
| 65,538 | 5.807 | 4.872 | 58.778 | 55.750 | 171,348,366,808 | 775,028,448 |

Both populated indexes selected 14 additional operations in the same
16 bodies. Both generated 18,235 source bytes with the same digest and
a 72,648-byte artifact. All variants entered the batch 20,637,792 times.
Against zero registrations, the small index saved 586,282,288 bytes
through the last return and retained another 8,448 bytes. Its median
early wall time rose 1.74%.

The full directory added 540,144 to 540,160 allocated bytes. Its early
median was 0.029 s lower. Its long median was 1.33% higher, with the
large variant slower by 1.148, 0.989 and 0.020 s. In the two [pairs with
intermediate measurements](splits.csv) the entire allocation difference
was present by the first marker. Each variant allocated exactly
159,086,477,312 bytes after that marker in both pairs. After the later
marker the larger variant still took 0.550 and 0.095 more CPU seconds.
The extra table construction alone cannot account for this difference
in the later interval. Its cause remains open.

The [differential run](verify.csv) used the large index. It compared
104,286 outer evaluations, including every outer trigger and sampled
other entries. Both the interpreter and the native version agreed with
the ordinary answer, fuel and depth. The driver uses private evaluator
tables for the alternatives and returns the ordinary answer. It also
checks depth and step exhaustion. The [fallback cases](fallback.csv)
include a stale solution witness, an unavailable compiler and reference
mode. Each had zero hits. The [six completed controls](controls.csv)
preserved their definition summaries and never reached the selected
site. Woset ends deliberately at a resource diagnostic with status 3.
It remains incomplete.

## Measure the effect of the two rules

Run [three more rotated rounds](effect.csv) to compare ordinary
evaluation (`base`), the previous generated plan with the index empty
and generation with the two new rules. Use medians within this series.
[Warm CPU](effect_splits.csv) subtracts the CPU reading at the later
marker, after loading, from the reading at return eight. The interval
covers the same 346,083,038 steps in each case.

| Evaluator | Wall s | CPU s | Warm CPU s | Allocated bytes | Live bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ordinary | 59.788 | 57.729 | 36.263 | 174,381,150,048 | 774,841,536 |
| Previous plan | 57.581 | 54.715 | 33.436 | 171,934,108,952 | 775,020,000 |
| Two new rules | 58.650 | 55.704 | 34.058 | 171,347,826,664 | 775,028,448 |

The new plan saved 3,033,323,384 allocated bytes (1.74%) against
ordinary evaluation. Its wall median was 1.90% lower, with pairwise
changes of +0.74%, −3.43% and −9.86%. Relative to the previous plan
it saved 0.34% in allocation but took 1.86% longer by wall median.
It lost two of three pairs. Compilation and loading together took a
median 0.886 s with two rules and 0.926 s without. The warm interval
also regressed 1.86% against the previous plan. The last round took
as much as 74.25 s on this shared machine. Keep the regressions and
the slow samples. These timings do not establish a reliable overall
speedup.

## Vary the number of active sites

An [exploratory run](pilot.csv) gave 16.255 ms for eight sites and
19.750 ms for 512 with individually emitted functions. That nine-round
run included ordinary evaluation and the plan interpreter. It preceded
the shared emitter. Use the subsequent same-binary comparison below
to judge sharing.

Create 512 distinct globals and solve one meta per global in a
synthetic evaluator. Each group of eight has one application of each
length from one through eight. The fourth is a transport at one. The
other seven are neutral and the four longer ones capture a binding.
Generate functions from the plans offline with the same emitter that
consumes observed solutions. Load both tables into the same test
executable. The checker and values are rebuilt in the same order.
At each site first compare the interpreter and both native tables
against ordinary evaluation on two inputs with the solution present
and then absent. Require equal values, step use and depth.

Time 1,048,576 calls per sample. Visit the first N sites cyclically,
switching inputs after each cycle. Each specialized call checks its
site guard. Restore the solution before timing. Rotate the four modes over
12 rounds, reversing the size order on even rounds. Keep the results
observable and verify fuel and depth. The warm CPU measurements
exclude preparation and native compilation. They measure crossing a
standalone function boundary. Woset uses the single-site emitter
inside a larger generated body.

The [emission trial](emission.csv) starts with all 512 prepared plans.
It alternates the order over ten rounds. Each sample generates a module
including the site array. Sharing emitted eight functions and 4,880
bytes of source against 512 functions and 179,270 bytes for individual
emission (−97.28%). Median CPU time fell from 674.5 to 182 µs and
managed allocation from 3,320,912 to 117,752 bytes. This excludes the
native compiler. This size measures source only.

The table gives median CPU milliseconds for each of two invocations
of the same binary, [first](active.csv) and [repeat](active_repeat.csv).

| Run | Sites | Ordinary | Plan | Individual | Shared |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 8 | 41.231 | 34.981 | 17.952 | 19.430 |
| First | 32 | 36.005 | 32.102 | 20.677 | 19.428 |
| First | 128 | 39.879 | 28.322 | 19.800 | 19.577 |
| First | 512 | 35.202 | 35.252 | 22.070 | 19.806 |
| Repeat | 8 | 36.733 | 33.100 | 18.889 | 21.517 |
| Repeat | 32 | 36.754 | 29.798 | 19.014 | 19.442 |
| Repeat | 128 | 41.319 | 31.930 | 22.600 | 20.624 |
| Repeat | 512 | 43.576 | 32.572 | 22.760 | 19.762 |

At 512 sites, sharing cut the individual median by 10.26% and 13.17%.
It won 19 of 24 paired samples. At eight sites it increased the median
by 8.23% and 13.91% and won only eight pairs. Individual emission used
22.94% and 20.49% more CPU at 512 sites than at eight. The shared
changes were +1.94% and −8.16%. Other timings varied substantially,
including a change of direction at 32 sites. Keep both emitters and
avoid inferring an automatic threshold from this workload.

Both native variants allocated 254,804,048 bytes per sample, down
27.68% from ordinary evaluation at 352,321,616 bytes. The interpreter
used 355,467,344 bytes. This synthetic experiment holds the mix of
operations constant. It leaves workloads with hundreds of unique
instruction sequences and little sharing open.

## Replay

Set `HERE` to this directory's absolute path. Use a disposable checkout
of `0ae0b77a` with the pinned switch active and `OPAM_SWITCH_PREFIX` set.
Use the same absolute `UPSTREAM` Cubical checkout at
`f92da774dd687f717fd0db4e095768e1b73c7a8f` and `FIXTURES` directory
as the previous trial. The index and Woset trials used the first
single-site emitter. The active trial adds the batch emitter. Restore
the byte pages after measuring the option array variant.

```sh
git -C "$HERE/../../../.." archive bbd8aa9a agda-oxide/semantics/eval_jit | tar -xf -
git apply "$HERE/../2026_12_14_eval_jit_paths/trial.patch"
git apply "$HERE/integration.patch" "$HERE/scale.patch"
ocamlopt -I +unix unix.cmxa measure.ml -o measure
dune build --root . --profile release agda-oxide/bin/agx.exe scale/scale.exe
cp _build/default/agda-oxide/bin/agx.exe paths.exe
_build/default/scale/scale.exe >index.csv
./measure ./paths.exe guard 3 empty,small,large >guard.csv
./measure ./paths.exe eighth 1 small,large,empty >eighth.csv
MARKERS=1 ./measure ./paths.exe eighth 2 large,small >repeat.csv 2>splits.csv
MARKERS=1 ./measure ./paths.exe eighth 3 base,empty,small >effect.csv 2>effect_splits.csv
./measure ./paths.exe eighth 1 verify >verify.csv
./measure ./paths.exe guard 1 reference,stale,broken,trusted_plan >fallback.csv
./measure ./paths.exe controls 1 base,large >controls.csv
git apply "$HERE/array.patch"
dune build --root . --profile release scale/scale.exe
_build/default/scale/scale.exe >option.csv
git apply -R "$HERE/array.patch"
git -C "$HERE/../../../.." archive bd6c13be agda-oxide/semantics/eval_jit | tar -xf -
git apply "$HERE/active.patch"
dune build --root . --profile release active/active.exe
_build/default/active/generate.exe measure >emission.csv
_build/default/active/active.exe >active.csv
_build/default/active/active.exe >active_repeat.csv
```
