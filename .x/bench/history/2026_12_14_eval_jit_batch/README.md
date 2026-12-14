# EvalJIT body selection and execution counters on Woset

[Decision 1299](../../../decisions/1299_eval_jit_batch.md) ·
[Selector](../../../../agda-oxide/semantics/jit/eval/admission.mli) ·
[Previous successor trial](../2026_12_14_eval_jit_successor/README.md)

## What changes at installation

Keep the same sixteen prepared plans, two selected solved leaves,
four maximum guards and one successor binding as in the previous
long-horizon trial. Compile a measured subset of whole case bodies
in one plugin. Retain the existing guarded plan interpreter for
every other body. The trusted runs adopt the result after the entry
guard. An entry miss takes the ordinary fallback. A separate diagnostic
run compares to ordinary evaluation. No user program is compiled.

The baseline for pricing is a checker with those plans installed and
no compiler invocation. Preparing the plans and the leaf source is
common work, including when no plugin is built. The ordinary checker
control installs no observer. The old trial could already put all
sixteen bodies into a plugin. Separate compilation here is a way of
measuring the fee charged by an independent decision at each body.

This is a checker-only experiment on Darwin arm64, OxCaml 5.4.0+ox,
release mode, one checking worker. Use
`Cubical/Relation/Binary/Order/Woset/Simulation.agda` at
[Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f).
The recording spends 11,463 evaluator steps, observes 19,726 events
and retains 218 operations. Hold the successor forecast at 12,168
throughout. Change only which bodies execute natively.

## Measure guarded execution on the same input

The [meter patch](meter.patch) binds the current process's
[`ri_instructions`](https://github.com/apple-oss-distributions/xnu/blob/main/bsd/sys/resource.h)
through [`proc_pid_rusage`](https://github.com/apple-oss-distributions/xnu/blob/main/libsyscall/wrappers/libproc/libproc.h).
It fails if the counter is unavailable or cannot fit in an OxCaml
integer. Five back-to-back reads on the test host differed by 5,828
instructions each. Keep the cost of the reads in the raw measurements.
There is no counter, C binding or compiler invocation in the installed
EvalJIT selector.

Use each body's first live guarded activation. Check its result, fuel
and depth against the reference on copied states. During the timed
work, nested dispatch goes to the same ordinary evaluator on both sides
to avoid crediting a child optimization to its parent. Warm each mode
once on its own state. Count 65,536 guarded calls per interval including
the loop, guard, body, allocation and any collections. Exclude plan
construction, source emission, compilation, loading, state copying,
comparisons and reporting. Alternate order four times per process.
Use fresh inputs from three fresh checker processes. See the
[process totals](probes.csv) and [intervals](intervals.csv), in blocks of
24 rows per process. Each row records a loop total.

| Body | Mask bit | Operations | Recorded hits | Plan instructions | Native instructions | Median paired saving | Bytes per call, plan → native | Steps either way |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 50 | 1 | 5 | 253 | 1,373.33 | 585.81 | 787.71 | 400 → 288 | 1 |
| 4620 | 2 | 11 | 178 | 15,010.81 | 12,757.21 | 2,253.77 | 4,952 → 4,496 | 9 |
| 4439 | 4 | 3 | 322 | 878.85 | 356.42 | 522.47 | 200 → 104 | 1 |

Report per-call medians separately for each mode. Compute paired savings
before taking their median. Each allocation interval includes 80 bytes
of measurement overhead. The repeated input does not sample subsequent
shape changes. Take the floor of the **smallest** paired saving over
the twelve comparisons for each body, giving 786, 2,248 and 522.
Unmeasured bodies have no offer. These are local observations at
specific checked sites. They do not justify rewriting another term.

## Price an entire publication

Use [three alternating rounds](setup.csv) of an empty publication, the
three singletons and their joint publication. Each uses a fresh checker.
Count source construction and writing through preparation of the compiler
arguments as `emit`. Count the child `ocamlopt` process with
`/usr/bin/time -lp` as `compiler`. Count the parent from just after
the wait through private loading and publication as `load`. The model
price is the sum of these three disjoint counts. It omits the parent's
spawn, wait and cleanup and does not separately count assembler or linker
descendants. The `checker` column already contains the parent work.
For whole-process comparisons add only `compiler` to `checker`.

| Plugin | Source bytes | Median emit | Median compiler | Median load | Median of the total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Empty | 76 | 1,894,215 | 548,403,655 | 20,975,121 | 571,087,914 |
| 50 | 682 | 1,913,134 | 687,131,763 | 20,926,033 | 709,971,668 |
| 4620 | 1,680 | 1,871,850 | 860,601,601 | 21,036,014 | 883,518,850 |
| 4439 | 267 | 1,890,532 | 567,875,121 | 20,871,395 | 590,981,319 |
| Together | 2,479 | 1,958,231 | 945,274,261 | 20,997,857 | 968,589,910 |

The joint count is 55.34%, 55.87% and 55.74% below the sum of the
three singleton counts within each round. Price one common fee at
571,087,914. Subtract it from each singleton median to obtain the
marginal fees 138,883,754, 312,430,936 and 19,893,405. In the first
round the smallest singleton cost less than the empty plugin, so a
single difference is particularly unreliable. The additive forecast
of 1,042,296,009 exceeds the joint calibration median by 7.61%.
Some later builds also cost more than the forecast.

## Use the observed demand

The [priced experiment](prices.patch) gives an offer to each of the
three recorded bodies only at its expected width. Charge no additional
miss work because both modes run the same entry guard and fallback.
Cap the supplied window forecast by the available fuel divided by
the recording cost. These are sensitivity tests. The checker has no
oracle for future visits.

```text
saving per window = 253 × 786 + 178 × 2248 + 322 × 522 = 767,086
joint surplus at 1,358 windows = −593,221
joint surplus at 1,359 windows = +173,865
```

At 1,359 windows `split` charges the entire fee to each single body
and chooses none. With 19 operations `joint` chooses all three. At
11 operations, 3,000 windows favor bodies 50 and 4439 (`small`).
At 12,168 windows body 4620 alone wins that budget (`tight`).
The unused budget in the first case is intentional. See the
[initial decisions](policy.csv) and the [final replay](conformance.csv).
A fixed body ID, forecast or price belongs only to the pinned experiment.

## Select before emitting

Compare [full rows](full_rows.csv) and [the restricted capacity range](selection.csv)
with the [same inputs](selection.patch). Time-independent columns give
the operation budget, selected count, repetitions, instructions and
allocated bytes. Totals include the loop. The digest of ordered indices
is taken outside it. All paired digests agree. For uniform unit widths
also check the original site selector by direct equality. Measure
estimation and selection together as well as selection over prebuilt
offers. For 512 inputs the conflict cases repeat 64 times, the other
cases 1,024 times. The three-body cases repeat 65,536 times.

| Selection only | Candidates | Budget | Chosen | Full instructions | Restricted instructions | Full bytes | Restricted bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Below fee | 3 | 19 | 0 | 219 | 223 | 64 | 64 |
| Joint build | 3 | 19 | 3 | 544 | 545 | 112 | 112 |
| Small budget | 3 | 11 | 2 | 2,687 | 2,957 | 552 | 584 |
| All fit | 512 | 512 | 512 | 55,978 | 56,211 | 4,184 | 4,184 |
| Sparse | 512 | 64 | 64 | 21,140 | 21,142 | 600 | 600 |
| Equal widths ranked | 512 | 64 | 64 | 956,305 | 952,725 | 34,656 | 34,656 |
| One operation over budget | 512 | 512 | 511 | 15,169,759 | 332,361 | 61,697 | 24,961 |
| Widths 1 and 2 | 512 | 512 | 365 | 14,742,939 | 5,385,701 | 57,025 | 38,649 |
| Widths 5 through 8 | 512 | 512 | 91 | 12,334,186 | 11,269,936 | 48,257 | 48,313 |

The live interval for a prefix of width `w` spans
`max(0, w − (W − B))` through `min(w, B)` for total eligible width
`W` and budget `B`. This drops most of the work when the widths barely
exceed the budget. At excess one it cuts selection instructions by
97.8%. For larger excess the bound approaches the original budget.
The extra bounds and recovery cost 10.0% and 32 bytes on the small
contested case. At equal widths callers with only unit offers should
use `Admission.select` directly. The sparse control took 13,210
instructions compared with 21,142 for the width-aware path.

With the actual three offers, estimation and joint selection took
about 1,258 instructions and 384 bytes. Declining at 1,358 windows
took 959 instructions and 336 bytes. These counts cover the three
priced decisions in isolation. The whole checker also pays for
recording, lowering, finding the eligible bodies, installing plans
and interpreting or compiling them.

## Recheck on the live workload

Use the [control driver](controls.patch) and [short runs](final_guard.csv).
`base` is ordinary evaluation without an observer. `short` forecasts
837 windows and interprets the plans. `long` forecasts 12,168 windows
and compiles three bodies. `all` forces the previous sixteen and checks
the prior source digest. For that control mask 7 covers all three
measured bodies and thirteen more bodies are forced. The body count
distinguishes it from the priced batch.

`execution` counts checker instructions after installing the plans to
entry at the requested marker. This includes all intervening checker
work and GC. `execution_bytes` uses the same start and the allocation
sample in the marker. The ordinary control has no installation marker,
so both cells are empty. The following instruction counts are billions
per run, in forward and reverse order. Totals include compilation.

| Short run | Execution 1 | Execution 2 | Total 1 | Total 2 | Allocated bytes at marker |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ordinary | — | — | 89.074 | 90.958 | 12,468,061,952 |
| Plans only | 51.893 | 53.573 | 88.597 | 90.906 | 12,429,976,712 |
| Three bodies | 51.430 | 52.944 | 89.264 | 91.350 | 12,313,600,936 |
| All sixteen | 51.459 | 52.144 | 91.443 | 92.259 | 12,190,802,664 |

At 43,265,742 evaluator steps, forcing the three bodies saves 0.89%
and 1.17% during execution against plans only. Total instructions
increase 0.75% and 0.49%. The short forecast correctly declines.
Compiling sixteen increases total work by 3.21% and 1.49% against
plans only. Three-body publication took 1.116 and 1.157 billion
instructions here. The calibration model underprices both.

At 523,636,858 steps the [two paired runs](eighth.csv) compare plans
only (mask 0) and three bodies. Both take the all-fit or no-generation
path, before the change to contested selection. Each records 20,637,792
hits and 19 misses. After installation both orders save 1,703,187,000
bytes (1.00%). Execution instructions **increase 1.16%** in the first
pair and **decrease 3.35%** in the second. Checker plus compiler changes
by +1.26% and −3.32%. Even the two plan controls differ by 23.2 billion
execution instructions, exceeding the 8.29 billion predicted surplus
at 12,168 windows. There is no stable end-to-end gain here.

In a separate [final long run](final_long.csv), use the same driver
and compiler as the short controls, in the order shown. One observation
per mode gives the following comparison.

| Mode | Checker + compiler | After installation | Allocated bytes at marker | Total vs ordinary |
| --- | ---: | ---: | ---: | ---: |
| Ordinary | 1,077,724,826,212 | — | 174,381,150,240 | — |
| Three bodies | 1,009,357,295,909 | 949,094,454,792 | 172,112,990,280 | −6.34% |
| All sixteen | 992,985,638,576 | 929,686,900,132 | 170,327,314,624 | −7.86% |

The comparison to ordinary evaluation includes the effect of the
interpreter and other previously developed optimizations. It cannot
attribute the full difference to compilation. The three-body build
cost 1.10 billion instructions against 2.91 billion for all sixteen,
but the three-body run used 1.65% more total instructions and allocated
1,785,675,656 more bytes at the marker. Missing prices exclude thirteen
candidates. The optimizer maximizes the supplied offers, with no
claim of a global optimum on the workload. The next question is how
to sample later inputs and price those remaining bodies without
crediting the same nested work twice.

### Verification boundary

All accepted runs reach the declared marker and deliberately stop
with the resource diagnostic and exit status 3. The long runs also
match the intermediate fuel, origin, solved counts, meta counts,
postponed counts, eight retry states and selection counts. No prefix
is evidence that the entire module passed. A trial interrupted while
reading an input file was discarded before the first marker and
rerun. The [initial verification](verify.csv) and the four final
verification configurations each compare 7,123 sampled entries
including the target against ordinary evaluation. The checks cover
results, fuel and depth, plus two step failures, depth exhaustion
and a rejected depth guard. Unselected entries in these checks run
the plan interpreter. The checks are executable differentials.
They do not establish CertificateEval or verify the native compiler.

The [Agda model](../../../../agda-oxide/semantics/jit/eval/admission.agda)
proves that the abstract recurrence attains the optimal feasible gain.
Native unit tests enumerate all subsets for 7,776 five-entry inputs
and seven budgets each. They check the strict fee boundary, stable
ties, packed recovery across words, oversized entries and carries.

## Reproduce

Use a disposable extraction of
`0ae0b77afd95fcf6a304264c119b098e4deba52e` outside any other Git tree.
Use the pinned switch, with `OPAM_SWITCH_PREFIX` set, a macOS host
exposing both instruction counters, and the pinned Cubical checkout
as `UPSTREAM`. Set `HERE` to the absolute path of this history directory
in the project checkout. Keep the experimental compiler and its
private native loading out of installed binaries.

```sh
ROOT="$HERE/../../../.."
PREVIOUS="$HERE/../2026_12_14_eval_jit_reuse"
git -C "$ROOT" archive 49b05018 agda-oxide/semantics/jit/eval | tar -xf -
git apply "$HERE/../2026_12_14_eval_jit_paths/trial.patch"
git apply "$HERE/../2026_12_14_eval_jit_rules/integration.patch"
git apply "$HERE/../2026_12_14_eval_jit_schedules/woset.patch"
git apply "$PREVIOUS/shared.patch"
git apply "$PREVIOUS/admit.patch"
git apply "$HERE/../2026_12_14_eval_jit_successor/trial.patch"
git apply "$HERE/meter.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe group.exe
ocamlopt -I +unix unix.cmxa counts.ml -o counts
./counts guard 3 empty,1,2,4,7 >setup.csv
printf '%s\n' 'body,round,mode,repeats,instructions,bytes,steps' >intervals.csv
./counts guard 3 probe >probes.csv 2>>intervals.csv
./counts guard 1 verify >verify.csv

git -C "$ROOT" archive 3eb59d4a agda-oxide/semantics/jit/eval | tar -xf -
git apply "$HERE/prices.patch"
git apply "$HERE/full_rows.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe priced.exe
ocamlopt -I +unix unix.cmxa counts.ml -o counts
./counts guard 1 short,below,split,joint,small,tight,long,verify >policy.csv
./counts eighth 2 0,long >eighth.csv
git apply "$HERE/selection.patch"
dune build --root . --profile release planning/selection.exe
_build/default/planning/selection.exe >full_rows.csv

git apply -R "$HERE/full_rows.patch"
git apply "$HERE/controls.patch"
dune build --root . --profile release planning/selection.exe agda-oxide/bin/agx.exe
_build/default/planning/selection.exe >selection.csv
cp _build/default/agda-oxide/bin/agx.exe final.exe
ocamlopt -I +unix unix.cmxa counts.ml -o final_counts
./final_counts guard 2 base,short,long,all >final_guard.csv
./final_counts guard 1 below,split,joint,small,tight,verify_short,verify_small,verify_tight,verify >conformance.csv
./final_counts eighth 1 base,long,all >final_long.csv
```
