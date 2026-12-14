# Observed applications in Woset Simulation

Use the [slot-call compiler](../../../decisions/1388_eval_jit_slot_calls.md) with the core at
`16b3ca3d`. The private driver applies to the checker after
[transport line sharing](../2026_12_15_line_bounds/README.md). The
[older calibration](../2026_12_14_eval_jit_sampling/README.md) measured
compiled case bodies on another revision. Its cutoff of at least 64,890
solutions at origin 11452 no longer identified the eight retries in a
650M-step survey. Do not transfer the old prices to these results.

## Observe the current checker

A 100M-step survey on the pulled checker at `08117919` counted
54,068,707 entries to `eval_meta_slice`. Of these 51,366,763 had an
empty tail, unique inference and a reusable opening. Within that set,
32,096,547 solved leaves returned a variable. The ordinary evaluator
already reads those slots directly. Another 3,689,058 exposed an
application headed by a variable. This last count includes arbitrary
arguments and gives an upper bound on the new opportunity.

The [private checker](trial.patch) observes full slices at origin 11452
with IDs below 131,072. This numeric origin is a workload-specific
diagnostic selector. Record the first 65,536 eligible observations on
one worker. Count consecutive observations of the same solution object
and arity at each site. Prepare up to 32 plans in descending count order,
breaking ties by ID. Use the real solution guards, one shared function
per distinct schedule and a direct site table. Skip the observer on
unselected IDs after the window. The diagnostic cutoff deliberately
uses frequency to compare two widths. Frequency alone does not justify
production admission.

All 100M-step runs selected at 85,035,667 remaining steps when enabled.
They stopped at origin 11459 with 64,495 solved metas, 68,925 metas
and 32 pending constraints. All reported resource exhaustion and exit
status 3. The measurements cover a prefix. The checker never completed
this module. A match of the counters cannot validate every solution.

## Separate dispatch, execution and generation

Use one fresh process per row on macOS arm64, OxCaml 5.4.0+ox, one worker.
Sum the compiler child and checker retired instructions from
`/usr/bin/time -lp`. The checker owns recording, emission, private loading,
guard checks and counters. Allocations are cumulative managed bytes of
the checker at exit. The ordinary control includes the dormant hook.
[Raw rows](totals.csv) follow execution order. Suffixes denote repeat
runs. Use the median of each metric independently for the three repeated
configurations. Other rows have one observation.

| Policy | Runs | Sites | Hits | Misses | Compiler G | Total G | Checker allocated GB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Hook off | 3 | 0 | 0 | 0 | 0 | 207.255 | 32.243 |
| Observe only | 1 | 32 | 0 | 0 | 0 | 207.964 | 32.248 |
| Global heads, native | 1 | 23 | 1,082,127 | 25,296 | 1.456 | 209.498 | 32.174 |
| Include slot calls, native | 1 | 32 | 3,342,987 | 37,600 | 1.565 | 208.717 | 31.728 |
| Include slot calls, interpreted | 1 | 32 | 3,342,987 | 37,600 | 0 | 207.175 | 31.822 |
| Frequent five, native | 3 | 5 | 2,619,493 | 22,124 | 0.951 | 207.663 | 31.816 |
| Frequent five, interpreted | 3 | 5 | 2,619,493 | 22,124 | 0 | 206.563 | 31.868 |

Increasing the observation cutoff from 32 to 256 retained two neutral
applications and three slot calls. The native source shrank from
6,802 to 912 bytes. The two single calls paid for one shared schedule.
Interpreting the five saved 0.33% of median instructions and 1.16%
of allocation against the dormant hook. Generating those functions
cost 0.20% more instructions and saved 1.32% of allocation. Three
observations on a busy host cannot establish a general speedup.
The installed checker has no hook or compilation costs.

## Verify a sample and price individual sites

In a separate 24M-step run, check two guarded visits per selected
site. Each comparison forks the checker for the ordinary slice, plan
and generated function, disables nested observation and checks the
value, fuel and depth. All 64 agreed. The live check used the generated
answer in this private TrustedEval experiment. It stopped at origin
11452 with 64,486 solutions, 68,925 metas and no pending constraints.
Independent native tests also cover stale evidence and exhaustion.

[Site rows](sites.csv) combine the 100M hit counts with two isolated
loops of 256 calls per implementation from the shorter validation.
Reverse the order on the second input. The instruction, allocation
and step columns sum both loops. The final step totals agree between
implementations. The loops include the batch guard and exclude site
dispatch. Reuse the scratch state within each loop. These samples
do not predict the cost of arbitrary inputs or cold execution.

* Meta 14408 applies slot 5 to slot 0. Meta 14409 applies slot 4 to slot 0.
  Each ran 954,461 times in the wide and five-site runs. Each saved
  424 instructions and 192 bytes per sampled call. Neither spent fuel.
* Meta 4675 applies slot 2 to the result of applying slot 1 to slot 0.
  It saved 448 instructions and 168 bytes per sampled call. Both paths
  charged one step.
* Slot site 15589 and several transport samples cost more instructions
  in generated code. Two visits cannot price the changing callee work
  of a higher-order function reliably.

Extrapolating the five sampled per-hit differences over the observed
counts gives 956M instructions before misses, dispatch and setup.
The compiler alone needed a median 951M. Count only the incremental
saving over the active interpreted plan when deciding whether to
compile it. Keep slot calls opt-in.

## Repeat after constructor fields changed

With the [operand fields](../2026_12_15_operand_fields/README.md)
at `53c46887`, the 24M-step validation again matched all 64 samples
and generated identical source. A 100M-step run of the five interpreted
plans repeated the same 2,619,493 hits, 22,124 misses and final counters.
These checks are separate from the medians above.

## Reproduce

Use a disposable extraction of this revision. For the exact measured
tree extract `16b3ca3d` and overlay `agda-oxide/semantics/jit/eval`
from this change. Set `UPSTREAM` to the absolute path of Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`, `OPAM_SWITCH_PREFIX`
to the pinned OxCaml switch, and `BENCH` to the absolute path of this
directory in the checkout. The patch uses the macOS instruction counter
from the earlier batch experiments and loads private generated code.

```sh
git apply "$BENCH/trial.patch"
dune build --root . --profile release -j 3 agda-oxide/bin/ag2o.exe
cp _build/default/agda-oxide/bin/ag2o.exe replay.exe
ocamlopt -I +unix unix.cmxa measure.ml -o measure
METER=1 TRIAL=verify SLOTS=1 MIN_HITS=32 ./measure ./replay.exe livecheck 24000000 native w
METER=1 TRIAL=native SLOTS=1 MIN_HITS=256 ./measure ./replay.exe five 100000000 native w
```

Use `native` with `SLOTS=0 MIN_HITS=32` for `baseglob`. Set `SLOTS=1`
for `wide` at 32 or `five` at 256. Use `TRIAL=plan` for the corresponding
interpreted runs, `off` for `baseoff` and `observe` for `train`.
Each invocation writes the checker's stdout and stderr under the caller's
prefix. Read the child counter first and the parent counter last when
compilation occurs. Repeat the five-site and off controls in the order
shown in the CSV.
