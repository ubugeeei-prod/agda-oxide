# Price execution and specialization at the same five sites

Compare the [EvalJIT execution choices](../../../decisions/1389_eval_jit_execution.md)
on `5d50ca72`. This is a diagnostic Woset Simulation prefix on Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`, macOS arm64, pinned
OxCaml 5.4.0+ox release build, one worker. Every process exhausted its
budget with status 3. These are neither full module checks nor a comparison
of the runtimes of other languages.

## Hold the operation fixed

Start with the [slot-call replay](../2026_12_15_eval_jit_slot_calls/README.md).
Keep its diagnostic origin, 65,536-entry observation window and cutoff
of 256 visits per site. The same five sites share three functions. For
this experiment capture the generated 912-byte source ahead of time.
Check for an exact source match at installation in every active mode.
Bind the chosen implementation to each site once. The earlier native
trial read a global product and indexed the batch on each hit. Use
the controls here for all comparisons within this experiment.

| Mode | What executes after a guard hit |
| --- | --- |
| off | Ordinary checker with the private hook dormant. |
| plan | Interpret the prepared applications. |
| native | Compile the batch with `ocamlopt` during checking and load it privately. |
| linked | Execute those three functions compiled into the checker at build time. |
| guarded | Use the linked functions with two local shortcuts on variable-headed calls. |

The last two controls assume the required code is already available.
They include neither a generator for arbitrary schedules nor a cost
for learning which functions to build. Linking in advance tests how
much a cheap backend might buy. It does not measure copy-and-patch.
The guarded control has no graph of versioned successors. These results
cannot measure a full lazy basic block versioning compiler.

## Count live function shapes

One separate `plan` run inspects the function cells after each accepted
slot application. It reaches the same 100M-step marker as the cost runs.
The extra counters are off during cost measurement.

| Meta | Expression | Observations of its live function |
| --- | --- | --- |
| 14408 | `f x` | 954,153 lambdas with body `Var 9`, 160 with `Var 5`, 148 with applications |
| 14409 | `f x` | 954,153 lambdas with body `Var 7`, 308 with lambdas |
| 4675 | `f (g x)` | All 153,598 outer functions had body `Var 0`. All inner heads were `VDef`. |

For the direct calls, a single test for a lambda with body `Var k`
and `k > 0` covers both sites. Retrieve cell `k - 1` from the **current**
closure, without retaining values or generating code per index. For
the nested call, preserve the application of `g` and pass its result
through an outer identity. In both cases perform the usual depth check
and use `Eval.apply` if the shape is different. The ordinary evaluator
already implements both reductions in `apply_body`.

## Isolate a hit

In each 24M-step validation run, compare two live inputs per site on
separate checker copies. Ordinary evaluation, plan, native, linked and
guarded execution agreed on result, remaining fuel and depth on the
ten comparisons. The three runs repeat the same positions. They do
not cover all inputs or establish correctness of the generated code.

For each input, repeat each implementation 256 times on its own scratch
state with nested observation disabled. Reverse order for the second
input. Include the plan guard where applicable, exclude site selection
and count instructions with `proc_pid_rusage`. An initial pilot repeatedly
picked up more than 100M extra instructions in one loop at 4675. Collect
before each timed loop and report collection deltas in [samples.csv](samples.csv).
Compute the median of three runs per input, sum the two medians and
divide by 512. Round to whole instructions per call.

| Meta | Hits at 100M steps | Ordinary | Plan | Native | Linked | Guarded |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 14408 | 954,461 | 862 | 444 | 438 | 429 | 364 |
| 14409 | 954,461 | 852 | 434 | 428 | 419 | 354 |
| 4675 | 153,598 | 1,268 | 844 | 820 | 805 | 743 |
| 55598 | 278,487 | 894 | 927 | 755 | 740 | 740 |
| 55600 | 278,486 | 894 | 927 | 755 | 740 | 740 |

The two neutral applications cost 33 more instructions in the plan
than on the ordinary path. The generated version removes about 172
instructions relative to the plan. The direct slot calls dominate
hits but save just six instructions each from generation. Their
sampled fuel cost is zero. Neither frequency alone nor evaluator
steps alone predict the savings.

## Count the complete process up to the same cutoff

Each of the 15 cost runs stopped at origin 11459 with 64,495 solved
metas, 68,925 metas and 32 pending constraints. Every active mode
installed its routes at 85,035,667 steps remaining and recorded
2,619,493 hits and 22,124 site guard misses. A local closure test
inside an accepted site can still fall back to ordinary application.
Matching counters provide a progress check. They do not prove that
all checker states are identical.

Use the median of three fresh processes per mode for each metric.
The total sums checker and compiler retired instructions from
`/usr/bin/time -lp` per run. The compiler column counts the measured
`ocamlopt` child. No separate assembler or linker charge is estimated.
Allocation reports cumulative managed bytes in the checker alone.
The per-run data include checker peak RSS. G denotes a billion.

| Mode | Compiler G | Total G | Total range G | vs plan | Allocated GB |
| --- | ---: | ---: | ---: | ---: | ---: |
| off | 0.000 | 207.731 | 207.638–207.789 | +0.721% | 32.243 |
| plan | 0.000 | 206.244 | 206.156–206.344 | 0.000% | 31.869 |
| native | 0.945 | 207.386 | 207.251–207.618 | +0.554% | 31.816 |
| linked | 0.000 | 206.220 | 206.192–206.427 | −0.012% | 31.815 |
| guarded | 0.000 | 206.367 | 206.035–206.380 | +0.060% | 31.815 |

Linking the three functions in advance and testing the observed shapes
both change rank against plan execution across repetitions. The small
median differences do not establish a win. The plan itself saved 0.72%
against the dormant hook. This measures the value of interpreting the
specialized plan within this binary. It excludes the difference between
the dormant hook and the installed checker.

As a scale estimate, multiplying each sampled plan-to-native difference
by the corresponding 100M hit count gives 111M instructions, about
0.054% of the plan process. The compiler alone took 945M at the median.
At the same mix the sample would need about 22.3M hits to cover that
charge, before accounting for loading or changes in input. For linked
code the two local guards together suggest 134M further instructions
of opportunity. These extrapolations ignore changing arguments, misses
and interactions with the rest of the evaluator. Evaluate a larger
region with repeated work before investing in a faster code generator.

## Reproduce

Use a disposable archive of `5d50ca72`. Set `BENCH` to the absolute path
of this directory in the checkout, `UPSTREAM` to the Cubical root and
`OPAM_SWITCH_PREFIX` to the pinned switch. Use that switch on `PATH`.
The harness uses a development-only macOS counter and a private plugin.

```sh
git apply "$BENCH/../2026_12_15_eval_jit_slot_calls/trial.patch"
git apply "$BENCH/compare.patch"
dune build --root . --profile release -j 3 agda-oxide/bin/ag2o.exe
cp _build/default/agda-oxide/bin/ag2o.exe experiment.exe
ocamlopt -I +unix unix.cmxa measure.ml -o report.exe
METER=1 ./report.exe ./experiment.exe compare
```

The driver starts with the separate shape survey (`plan0.w.err`).
Each round starts with `verify` and then measures the five modes in
the order recorded in [prefix.csv](prefix.csv). Every output name
includes the mode and round. Collect `loop` lines from validation,
`stats` and `end` from every run and the last process counter per
checker. In `native` the first counter belongs to the compiler.
