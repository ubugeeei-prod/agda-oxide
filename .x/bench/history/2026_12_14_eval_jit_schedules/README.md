# EvalJIT schedule pricing in retired instructions

[Decision 1285](../../../decisions/1285_eval_jit_schedules.md) ·
[Batch implementation](../../../../agda-oxide/semantics/jit/eval/README.md) ·
[Previous admission study](../2026_12_14_eval_jit_admission/README.md)

Use one checker worker, OxCaml 5.4.0+ox and the same arm64 macOS
host throughout. Concurrent work makes elapsed time unreliable here.
Count evaluator steps to check matched progress. Use retired instructions
to estimate machine work, with allocation, emitted bytes and algorithmic
bounds as separate measurements. No architecture-specific optimization
or counter dependency enters the library.

The macOS `/usr/bin/time -lp` counter covers the measured process.
Wrapping a child separately reported distinct counts for the child
and wrapper. Measure the checker and its `ocamlopt -O3 -shared`
child separately. Their sum excludes other processes such as the
assembler and linker. It includes process startup, the checker-side
loader and the garbage collectors. It does not predict elapsed time,
cache effects or costs on another machine. Even instruction counts
vary, especially in the compiler.

## Which functions can be shared?

Use the [Woset driver](woset.patch) with the previous 16 selected
bodies and their 218 operations. Keep the observed site guards,
solution, definition and operand checks. Gather additional leaves
after selecting the containing bodies. Replace unselected leaves
with their existing solved terms. A selected leaf uses the emitted
slot for its action and ordered input instructions. Each body still
checks its own plan before passing the head and its own residual
table. The experiment compiles a private plugin inside the checker.
It changes neither the installed checker nor user-program compilation.

The [three alternating samples](observations.csv) at `37f4046e`
stop at the guard marker after 43,265,742 steps. Each TrustedEval
run without a calibration loop has 1,420,215 hits and 19 misses at
the enclosing-body dispatch. These are separate from the leaf calls.
Compare medians of counts per process and of the paired sums. The
median sum need not be the sum of the two medians.

| Additional leaves | Functions | Source bytes | Plugin bytes | Compiler instructions | Checker instructions | Paired total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| None | 0 | 14,445 | 72,456 | 2,489,649,236 | 86,622,134,934 | 89,111,784,170 |
| All inlined | 14 copies | 18,235 | 72,648 | 3,254,058,826 | 86,549,250,131 | 89,803,308,957 |
| All shared | 7 | 16,252 | 73,624 | 3,005,515,556 | 86,615,548,432 | 89,621,063,988 |
| Hottest pair shared | 1 | 14,715 | 72,824 | 2,579,567,561 | 86,540,487,539 | 89,120,055,100 |

Sharing all 14 leaves reduced compiler instructions by 7.64% and
source length by 10.87% relative to the inlined version. The checker
used 0.077% more instructions and the plugin grew by 976 bytes.
The combined count fell by 0.20% relative to inlining. All three
specialized versions still cost more than the no-leaf control on
this short prefix. The native compiler can change code layout and
inlining even when source functions are shared.

## Fit one schedule and test the decision boundary

Calibrate only the most frequent additional schedule. It occurs twice
in body 4620 with 178 entries per recording window. Each window spans
1,696 enclosing entries and costs 11,463 steps. Give the other 12
candidates no offer in the pricing trial. The enclosing bodies have
already been admitted. All prices below are incremental.

- In the `ordinary` and `shared` rows, append two isolated entries
  to the **same** plugin. Check the first live environment against
  ordinary evaluation on private tables before repeating each leaf
  2,097,152 times. Include the specialized guard. The probe checks
  equal values, depth and fuel. Divide the checker instruction
  difference by 4,194,304 calls. The three paired savings were
  134.88, 122.49 and 114.61. Credit the floored median of **122**
  per hit. The two leaf loops spend zero evaluator fuel at this input
  even though they execute machine instructions.
- The first function and site cost the difference of the `one` and
  `none` median compiler counts, 2,594,976,298 − 2,489,649,236 =
  **105,327,062**. The second site's estimate from `pair` minus
  `one` was negative. Clamp it to zero and assign the whole first
  charge to the function. Replacing a solved fallback with a shared
  call shortens this source. The sample cannot separate a small
  positive site cost from compiler variability. The zero estimate
  is specific to this experiment.
- Assume no extra misses at the two stable leaves after the body
  guard. The 19 outer misses already take ordinary fallback. This
  fit excludes offline calibration, assumes no further fixed charge
  for the existing plugin and approximates generation with compiler
  instructions. The measured checker counts still include selection,
  source generation and loading.

Per window each site saves an estimated 178 × 122 = **21,716**
instructions. The strict break-even point is 4,851 windows per site
or 2,426 for the pair. Cap the forecast at remaining fuel divided by
the observed window cost. Freeze the same prices for both builds.
Both selectors use the same shared emitter when they accept. Only
the placement of the charge changes.

| Forecast | Charge per site | Charge per function | Output |
| --- | ---: | ---: | --- |
| [837 windows](short_horizon.csv) | 0 sites | 0 sites | Identical empty-leaf source |
| [3,200 windows](final_guard.csv) | 0 sites | 2 sites | One shared function with a forecast surplus of 33,655,338 instructions |
| [12,168 windows](long_horizon.csv) | 2 sites | 2 sites | Identical pair source |

The short and long forecasts come from the earlier trial. The middle
forecast is a deliberately chosen sensitivity test in the interval
where the decisions differ. It is not an observed reuse prediction.
Run **that same forecast** to two different stopping points to expose
both the loss on an early exit and the gain from more actual reuse.

## Matched progress and fallback

The [final short run](final_guard.csv), [forward order](final_long.csv)
and [reverse order](final_reverse.csv) use `905b807d`. Compare the two
process counts added within each sample. The sign is the change from
site pricing to schedule pricing. Allocation is cumulative at the
marker, in bytes. Source digests were identical across builds at equal
selections.

| Stop and order | Evaluator steps | Site total | Group total | Instruction change | Allocation change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Guard, site first | 43,265,742 | 89,297,519,454 | 89,311,631,439 | +0.0158% | −20,037,128 |
| Eighth, site first | 523,636,858 | 986,439,643,735 | 985,941,700,207 | −0.0505% | −291,171,560 |
| Eighth, group first | 523,636,858 | 987,167,975,064 | 985,769,035,415 | −0.1417% | −291,171,560 |

The longer runs reached the same eight retries and 20,637,792 body
hits with 19 misses. On the short run the extra compiler work
exceeded the checker savings. At the eighth retry the compiler
difference alone ranged from 35 million fewer to 208 million more
instructions. The small combined differences warrant caution. The
[initial guard](validation.csv), [forward](long.csv) and [reverse](reverse.csv)
runs changed by +0.0390%, −0.0757% and −0.1209%, respectively.

Both builds made 7,123 sampled comparisons per configuration at the
guard marker for the full shared table and for the selected pair.
These differential runs returned ordinary results, compared values
and budgets against the interpreted plan and native code, and checked
step and depth exhaustion. This is executable conformance testing.
The [fallback run](fallback.csv) additionally checked reference
evaluation, stale dependencies, a missing compiler and the interpreted
plan. Stale code never ran and a failed compilation rejected the
batch. The legacy driver also records time, which is unused here.

**Every Woset run stopped intentionally with exit 3.** The driver
checks marker state, resource diagnostics and retry locations. The
workload remains incomplete. The experiment measures changes within
the same partial check, and establishes no whole-check speedup.

## Batch work and scaling

The [standalone driver](batches.patch) reuses the [512-site fixture](../2026_12_14_eval_jit_rules/active.patch)
and its eight repeated shapes. Each sample invokes `Batch.emit_selected`
512 times with prebuilt offers. Include admission, grouping and complete
source emission. Exclude compilation here. Verify original indices and
byte-for-byte equality with `Batch.emit` on the expected subset before
each loop. The `flat` control omits the new optional price and checks the
same output. The `split` case has no equivalent flat selection, so only
the two priced implementations run there. The separate installation
test checks the compiled table against ordinary evaluation on two
inputs per site before and after invalidation. It observed 64 installed
sites, 128 hits, 128 guard misses and 1,792 skipped entries, with equal
values, depth and fuel.

The [initial shared selector](initial.csv) at `37f4046e` sorts by
structural comparison and solves prefix combinations whenever distinct
sharing groups compete. The [optimized selector](optimized.csv) at
`905b807d` compares bounded input instructions directly, uses stable
sorting, checks whether the ranked choice is optimal and precomputes
profitable prefixes if it needs a search. These changes have no effect
on per-call dispatch. Each cell reports the median of three fresh
process counts divided by 512, rounded to whole instructions per
batch. Process startup, fixture construction and preflight are thus
amortized over the repetitions. The allocation columns measure only
the repetition loop, in bytes per priced batch.

| Sites and shape | Slots | Initial priced | Optimized priced | Optimized flat | Change vs initial | Initial bytes | Optimized bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 full | 8 | 297,374 | 292,726 | 285,933 | −1.56% | 44,688 | 44,688 |
| 32 full | 32 | 420,889 | 361,013 | 349,350 | −14.23% | 51,600 | 51,504 |
| 128 full | 128 | 1,018,964 | 661,534 | 629,773 | −35.08% | 79,296 | 78,768 |
| 512 full | 512 | 3,900,740 | 2,061,013 | 1,969,659 | −47.16% | 198,408 | 196,056 |
| 512 cold | 512 | 98,984 | 99,819 | 101,151 | +0.84% | 4,152 | 4,152 |
| 512 sparse | 512 | 667,775 | 513,708 | 477,647 | −23.07% | 68,000 | 67,760 |
| 512 rank | 64 | 10,334,693 | 1,809,264 | 1,302,669 | −82.49% | 106,280 | 103,632 |
| 512 tight | 64 | 10,007,281 | 1,604,907 | 1,079,946 | −83.96% | 66,752 | 64,104 |
| 512 split | 64 | 10,006,928 | 7,674,869 | — | −23.30% | 66,752 | 80,288 |

Cold has no positive offers and sparse has 64. Full and rank use
strictly decreasing site gains and a fee of one. Tight and split use
a fee of 12, with 64 sites worth 11 and the others worth 10. Tight
puts all 64 high offers on one schedule. Split scatters them across
eight schedules. Paying for all eight gives 608, whereas taking one
complete schedule gives 636. Prefix search still allocates scratch
there. In the two ranked cases the optimized priced path still costs
39–49% more than the flat control, which has no schedule charge to
validate. Use the independent path when all prices are site-local.

For `n` inputs and `p` positive sites, scanning and sorting cost
O(n + p log p) with bounded operand count. When ranking cannot settle
a capacity conflict, the prefix search adds O(p × slots) worst-case
work. The existing 512-site bound also limits the slot count. Code
emission writes one function per selected schedule and one table
entry per selected site.

## Replay

Use a disposable extraction of `0ae0b77afd95fcf6a304264c119b098e4deba52e`
as in the previous study. Activate the pinned switch, set
`OPAM_SWITCH_PREFIX`, and set `UPSTREAM` to the absolute checkout of
[Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f).
Set `HERE` to this history directory's absolute path. Use macOS with
access to the retired-instruction counters. The patches below are
development-only. They build and load native code in the private
experiment process.

```sh
ROOT="$HERE/../../../.."
RULES_DIR="$HERE/../2026_12_14_eval_jit_rules"
git -C "$ROOT" archive 37f4046e agda-oxide/semantics/jit/eval | tar -xf -
git apply "$HERE/../2026_12_14_eval_jit_paths/trial.patch"
git apply "$RULES_DIR/integration.patch"
git apply "$RULES_DIR/active.patch"
git apply "$HERE/../2026_12_14_eval_jit_admission/compact.patch"
git apply "$HERE/woset.patch"
git apply "$HERE/batches.patch"
ocamlopt -I +unix unix.cmxa counts.ml -o counts
ocamlopt -I +unix unix.cmxa batches.ml -o batches
ocamlopt -I +unix unix.cmxa measure.ml -o measure
dune build --root . --profile release agda-oxide/bin/agx.exe active/price.exe active/check_sites.exe
cp _build/default/agda-oxide/bin/agx.exe study.exe
_build/default/active/check_sites.exe
./batches _build/default/active/price.exe 3 >initial.csv
./counts guard 3 ordinary,shared,none,one,pair,inline,all >observations.csv
export SITE=0 PRICE=105327062 SAVING=122 WINDOWS=3200
./counts guard 1 verify,verify_group,site,group >validation.csv
./counts eighth 1 site,group >long.csv
./counts eighth 1 group,site >reverse.csv

git -C "$ROOT" archive 905b807d agda-oxide/semantics/jit/eval | tar -xf -
dune build --root . --profile release agda-oxide/bin/agx.exe active/price.exe active/check_sites.exe
mv study.exe initial.exe
cp _build/default/agda-oxide/bin/agx.exe study.exe
_build/default/active/check_sites.exe
./batches _build/default/active/price.exe 3 >optimized.csv
./counts guard 1 verify,verify_group,site,group >final_guard.csv
WINDOWS=837 ./counts guard 1 site,group >short_horizon.csv
WINDOWS=12168 ./counts guard 1 site,group >long_horizon.csv
./counts eighth 1 site,group >final_long.csv
./counts eighth 1 group,site >final_reverse.csv
./measure ./study.exe guard 1 reference,stale,broken,trusted_plan >fallback.csv
```
