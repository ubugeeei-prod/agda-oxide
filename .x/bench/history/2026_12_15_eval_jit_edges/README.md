# Propagate the use of one live argument

Run the private [slot-call experiment](../2026_12_15_eval_jit_slot_calls/README.md)
with the [edge interpreter and emitter](../../../../agda-oxide/semantics/jit/eval/eval_jit.ml)
on top of `8175df99`. The workload is Cubical Woset Simulation at
`f92da774dd687f717fd0db4e095768e1b73c7a8f` on macOS arm64, OxCaml
5.4.0+ox release, one worker. All processes reached a resource cutoff
with status 3. This is a prefix of a check. The installed checker has
no dependency on this experiment.

## Count opportunities before executing either application

Observe the first 65,536 eligible full slices at origin 11452. Require
256 visits to nominate a site. Keep the five selected plans. A separate
survey examines the next 65,536 attempts at these five sites. It samples
at entry, without forcing or applying the functions. It does not promote
a plan. The two global sites account for the other 14,545 attempts.

| Meta | Producer | Consumer | Count |
| --- | --- | --- | ---: |
| 14408 | Slot read | Capture | 23,450 |
| 14408 | Slot read | Other | 6 |
| 14409 | Slot read | Capture | 23,450 |
| 14409 | Slot read | Other | 6 |
| 4675 | General application | Identity | 4,079 |

No nested pair had two physically identical callees. No inner application
qualified as a discardable neutral extension. A general application
must still run. Forwarding preserves its result, including blockers,
and tests the depth limit for the outer application. The two direct
versions can each omit one read and the ordinary application dispatch
on a successful capture guard. They still check depth and look up the
current binding. The generic variable-body reduction already avoids
allocating an environment.

## Compare execution at the same sites

In the cost runs, `plan` uses the original interpreter immediately.
Both `edge` and `native` use it for the next 65,536 selected attempts,
recording at most 512 per slot site. They then install the same three
versions with two unchanged global plans at 83,844,811 remaining steps.
Each direct site saw 510 captures and two other consumers. The nested
site saw 512 identities. Use unit hit and miss weights, one window and
zero setup for this diagnostic selection. This deliberately admits
majorities to measure their cost. The totals include actual setup and
misses. These weights are unsuitable for deployment.

The 24M-step verification run compared value, depth and remaining fuel
with ordinary evaluation on two fresh forks per site for each execution
path. It then measured [256 repetitions](loops.csv) per input and path
with the macOS process counter. The second sample reversed the order.
For meta 14408, plan and edge took about 446 and 372 instructions per
invocation. For 14409 they took about 436 and 362. Neither direct call
spent fuel. For 4675 the counts were 846 and 794–807 with one tick per
call. Generating code for 14408 saved another 24 instructions per call.
The repeated loops include counter overhead and occasional collection.
They are distinct from the whole-process measurements.

## Pay the compiler once

The [nine runs](prefix.csv) rotated order over three rounds. All reached
origin 11459, 64,495 solved metas out of 68,925 and 32 pending constraints.
Each recorded 2,619,493 plan hits and 22,124 site misses. Shape fallback
within an accepted site counts as a plan hit. Matching progress counters
alone cannot establish checker equivalence.

| Mode | Median total G | Range G | Median checker GB allocated |
| --- | ---: | ---: | ---: |
| plan | 206.611 | 206.601–206.987 | 31.868 |
| edge | 206.651 | 206.454–206.882 | 31.868 |
| native | 207.120 | 206.923–207.257 | 31.817 |

G denotes a billion instructions. Add the measured `ocamlopt` child
to the checker per run. Separate assembler and linker costs are
unpriced. The compiler consumed a median 938M for 1,229 bytes of source.
The checker spent a median 12.0M during native installation, including
11.7M from requesting compilation through loading. Both columns are
already included in checker totals. Peak RSS and managed bytes refer
to the checker. The edge median was 0.019% above plan and the native
median 0.227% above edge. Ranges overlap. No end-to-end gain is established.
Even 74 saved instructions on every one of the 1,908,922 direct hits
would remove only about 0.068% of the plan total.

## Reproduce

Use a disposable archive containing this change. Set `BENCH` to this
directory's absolute path, `UPSTREAM` to the Cubical root and
`OPAM_SWITCH_PREFIX` to the pinned switch with its binaries on `PATH`.
The driver uses the development-only Darwin counter and private Dynlink
loader from the first patch.

```sh
git apply "$BENCH/../2026_12_15_eval_jit_slot_calls/trial.patch"
git apply "$BENCH/compare.patch"
dune build --root . --profile release -j 3 agda-oxide/bin/ag2o.exe
cp _build/default/agda-oxide/bin/ag2o.exe edges.exe
ocamlopt -I +unix unix.cmxa measure.ml -o compare
METER=1 ./compare ./edges.exe
```

Read `edges` in `survey.w.err` as meta, site misses, repeated callees,
then rows Read, Extend and Call with columns Identity, Capture and
Other, followed by selection. Use `loop` in `verify.w.err` and the
`installed`, `generated`, `stats`, `end` and process counters in each
cost run. The final counter belongs to the checker.
