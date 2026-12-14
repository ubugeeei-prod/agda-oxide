# Specialize evaluation paths observed during Woset conversion

[Decision](../../../decisions/1268_eval_jit_paths.md)

This experiment compiles operations inside the evaluator used for type
checking. The generated function takes a live checker state, a table of
syntax nodes and the current open environment. It returns a semantic value.
The conversion algorithm and solver keep responsibility for the judgment.

Use release builds at `01b64aca7c44793fd72c453d97fe44cc11c56b71`, OxCaml
5.4.0+ox, Darwin arm64, one worker and the same absolute paths throughout.
The Woset input is `Cubical/Relation/Binary/Order/Woset/Simulation.agda`
at `f92da774dd687f717fd0db4e095768e1b73c7a8f`. All variants use
`--eval-mode native` unless the table explicitly names reference mode.
The existing Boolean selector stays enabled in the main comparison.

## What the checker sees

A preliminary survey of repeated lambda openings found the same 9,982
consecutive evaluator events in three long traces. The sequence crosses
several evaluator frames. A sequence of events alone lacks the evidence
to skip any of those calls. The recording starts from a call to
`Cubical.Displayed.Subst.Subst→DUA-uaᴰ`. The numeric IDs select
a diagnostic window at origin 11452. This experiment assumes that a
previous profile located the trigger. It includes online recording,
ranking and compilation after seven eligible calls.

In one 11,463-step invocation the recorder consumes 19,726 events.
Rank the other eligible definitions by observed call count times the
number of distinct solved metas used in the lowered body. Include the
trigger and fit 16 bodies in a single compilation of 218 operations.
The [plan inventory](trace.csv) gives counts for this recording.
The recorder keeps the first solution and arity per meta. It never embeds
an input value in the generated code.

Use the [same operations](trial.patch) for the array interpreter
and the generated OxCaml functions. The interpreted plan materializes
a slot array for each call. The compiler emits one local binding per
operation and reads the current environment through one list pattern.
Generated source contains only fixed templates and numeric operands.
Compile with the pinned `ocamlopt -O3 -shared`, load privately and publish
one immutable array of entries for the lifetime of this process.
The compiler worker and temporary files belong to this disposable driver.

## How to read the measurements

The [driver in the trial patch](trial.patch) starts a fresh process for
every row and rotates the order each round. `base` runs the ordinary
body with the same dormant observation hooks. `trusted_plan` directly
consumes the interpreted plan
result. `trusted_jit` directly consumes the generated result for that plan.
This last pair isolates execution of the plan. Compare with `base` for the
net effect of enabling specialization in this instrumented executable.

The same guard, two assignments and eight subsequent returns must agree
in remaining fuel, origin where recorded, solved and total metas, pending
count where recorded and retry level. Both selector counts stay at 273
and 259 at each retry. The eighth return has 126,354,893 of 650,000,000
steps left, 64,898 solved metas, 69,288 total metas and zero pending on
that return. A forced stop there must print the resource diagnostic,
exit with status 3 and leave standard output empty. **Woset remains
incomplete.** These observations cannot certify individual solutions.

Elapsed wall time includes compilation, loading, the final major
collection and exit. Process CPU time and cumulative managed allocation
end at the return before that collection. They exclude compiler child
CPU and its allocations. Live bytes are managed heap bytes after the
collection with the checker reachable. The artifact size is the file
size including metadata. Treat live bytes, file size and peak RSS as
separate quantities.

## Whole-process comparison

[Three rounds](eighth.csv) give the following medians. Allocation is
cumulative in decimal GB.

| Mode | Wall s | CPU s | Allocated GB | Live bytes |
| --- | ---: | ---: | ---: | ---: |
| Ordinary evaluator | 62.956 | 60.421 | 174.472 | 774,841,496 |
| Interpreted plan | 65.724 | 60.624 | 175.077 | 774,907,784 |
| Generated evaluator | 63.912 | 59.505 | 172.025 | 775,018,768 |

Both specialized variants entered the plans 20,637,792 times in each
round. The generated version saved 2,447,079,352 bytes (1.40%) against
ordinary evaluation and 3,051,422,616 bytes against the interpreter.
Median wall time fell 2.76% relative to interpreting the same plan.
The generated version retained another 177,272 managed bytes compared
with ordinary evaluation. The interpreted plan alone increased
allocation by 604 MB.

The generated evaluator took 1.52% longer by median wall time than the
ordinary evaluator. Its median process CPU time fell 1.52%. Paired wall
time changes were +7.11%, −8.71% and +7.07%. The second interpreted run
took 116.19 s and remains in the table's source data. These runs on a
shared machine show substantial timing variation. The first baseline
binary preceded a formatting pass over the diagnostic sources. The
later baselines used the formatted build. All baseline allocation and
progress observations agree.

One generated module contained 14,333 bytes of source and 72,360 bytes
of compiled artifact. Compilation and loading together took 0.667,
1.022 and 1.043 seconds. Even with that interval subtracted separately
from each elapsed time, the generated median is 63.245 s. This subtraction
is an estimate. A separate check using the [intermediate markers](warm.csv)
in rounds two and three excludes all setup before the later assignment.
The remaining 346,091,287 steps cost 40.168 and 36.499 CPU seconds
with ordinary evaluation and 35.450 and 37.551 with generated code.
The direction changes even in this warm interval.

## What the plan still delegates

For the [instrumented plan](attribution.csv), count the fuel spent by
each operation and subtract all nested operations already counted.
Charge the body tick separately on entry. The [breakdown](costs.csv)
partitions 105,666,364 steps, 20.18% of the total 523,645,107 through
return eight. The remaining 417,978,743 steps are outside the admitted
calls. The rows with a suffix break down their parent category by head
and must be excluded from the total.

| Operation | Visits | Exclusive steps |
| --- | ---: | ---: |
| Enter a body | 20,637,792 | 20,637,792 |
| Evaluate a solved leaf | 18,155,239 | 33,635,540 |
| Evaluate residual syntax | 12,832,951 | 20,697,858 |
| Apply a global through the evaluator | 12,994,322 | 21,319,165 |
| Saturated field operation | 2,957,451 | 9,376,009 |

The zero-step categories include 62,418,604 slot reads. Slot reads,
neutral spine construction, guard evaluation and level arithmetic still
cost CPU time. The solved, residual and generic call rows delegate
75,652,563 steps to the ordinary evaluator, 71.60% of the covered steps.
The entry and field rows together account for 5.73% of all steps.
Even the field row invokes the ordinary projection operation.
These shares describe work and cannot predict a speedup.

Within solved leaves, 6,521,181 applications headed by `PathP`
account for 12,895,752 steps. Another 246,686 headed by `primTransp`
account for 8,540,892. Together they account for 63.73% of solved-leaf
steps. Among residual terms, `compPathlEquiv` accounts for 10,868,955
steps in 123,343 visits. These are heads of expressions. The costs
include operand evaluation and callees outside the plans. For example,
the `PathP` count does not measure an expensive primitive reduction.

## Differential checks and fallback

`verify` runs the native and interpreted versions against independent
copies of evaluator-local mutable tables. Return the ordinary value
after comparing the complete result graph within the graph-walk
budget, remaining fuel and depth. Check every outer trigger and sample
other eligible outer entries on the dispatch counter modulo 1,024.
Nested calls during each comparison use the same variant as their
parent. This selection changes the measured dispatch count. The
verification totals count comparisons of outer entries. Additional
probes exercise zero fuel, exhaustion after 17 steps, depth exhaustion
with eight levels available and a guard miss with seven levels available.

`stale` invalidates one solution guard per plan without changing the
actual solver. `broken` tries a nonexistent compiler in the private
working directory. `record` performs recording and guards, then runs
the ordinary body. `single` restricts the generated batch to the first
body. `reference` requests the generated experiment with the reference
evaluator selected. The selector and experimental bodies stay inactive.

The [early controls](guard.csv) reach 606,726,009 remaining steps.
The single-body version runs 8,523 times and saves 16,396,360 bytes.
The batch runs 1,420,215 times and saves 166,645,936 bytes. The
stale and missing-compiler runs have zero plan hits. The [reference
control](reference.csv) has zero dispatches. All [six completed
controls](controls.csv) match their expected definition summaries in
both modes, with zero generated entries. They check scope and output
only. They cannot establish the correctness of an activated plan.

The [long differential run](verify.csv) compared 104,286 outer results
through the eighth return. No discrepancy appeared. This run includes
the sampled comparisons and uses ordinary answers throughout. The
counter and differential runs serve as checks. Their elapsed times
include substantial instrumentation and other concurrent verification.
The current driver emits the intermediate [warm markers](warm.csv) for
all rounds with `MARKERS=1`. The archived splits begin in round two,
when we started retaining those measurements.

## Replay

Start in a disposable checkout of the revision above with the pinned
switch active. Set `HERE` to the absolute path of this history directory
and `UPSTREAM` to the Cubical checkout for Woset. Set `FIXTURES` to the
absolute `.x/fixtures/git` directory with the original submodule revisions.
The controls use Cubical `b150186d2544e7efeddd31e5d14a8b9ecbb100f7`
and the standard library `2a5a0dec0a3cb5c87468ce101388a513d39dbf10`.
The executable sits next to `_build` so the loader can use the exact
interfaces of the running compiler build. Keep `OPAM_SWITCH_PREFIX` set.

```sh
git apply "$HERE/trial.patch"
ocamlopt -I +unix unix.cmxa measure.ml -o measure
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe trial.exe
./measure ./trial.exe guard 1 base,verify,stale,broken,single,record,trusted_plan,trusted_jit >guard.csv 2>trace.csv
./measure ./trial.exe guard 1 reference >reference.csv
./measure ./trial.exe controls 1 base,trusted_jit >controls.csv
MARKERS=1 ./measure ./trial.exe eighth 3 base,trusted_plan,trusted_jit >eighth.csv 2>warm.csv
./measure ./trial.exe eighth 1 verify >verify.csv
```

Run the extra counters in a separate build after the main comparison.

```sh
git apply "$HERE/attribute.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe attribute.exe
./measure ./attribute.exe eighth 1 trusted_plan >attribution.csv 2>costs.csv
```
