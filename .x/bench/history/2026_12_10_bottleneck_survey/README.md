# Native CLI and editor bottleneck survey

The measured revision is `a588331`. Rebuilding after the development-only
coverage change at `729ed36` produced the same `agx.exe` SHA-256. The
measurements use an Apple M5 with 10 physical cores, 32 GiB RAM, macOS 26.6.2,
the pinned OxCaml 5.4.0-ox9 switch, Dune 3.22.2, and hyperfine 2.0.0. See
[environment and input hashes](environment.json).

## Native entrypoints

Each case uses a fresh release executable, a normally warm filesystem cache,
five warmups, and 31 recorded runs. Hyperfine uses direct execution and
discards output. Before sampling, each CLI case exited successfully and
returned its expected declaration, proof count, or output marker. The two
file batches returned byte-identical ordered output at every worker count.
Each editor stream produced the expected replies, including every diagnostic
version and empty formatting edit list.

| Workload | Wall, mean ± σ (ms) | Wall median (ms) | CPU median (ms) | Instructions median (M) | Peak RSS median (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `--help` startup control | 2.05 ± 0.08 | 2.04 | 1.63 | 28.6 | 4.8 |
| Check one dependent identity | 2.19 ± 0.58 | 2.06 | 1.66 | 28.9 | 5.0 |
| Check 128 chained identities | 2.52 ± 0.06 | 2.52 | 2.10 | 38.0 | 7.2 |
| Format that same module | 2.11 ± 0.06 | 2.10 | 1.72 | 30.7 | 5.2 |
| Dump HIR for that module | 2.62 ± 0.11 | 2.59 | 2.18 | 40.0 | 7.4 |
| Dump the lossless tree for that module | 3.79 ± 0.07 | 3.79 | 3.37 | 69.0 | 10.0 |
| Prove 32 simple identity goals | 2.14 ± 0.04 | 2.14 | 1.76 | 31.0 | 5.5 |
| Check stdlib `Data/Nat/Base.agda` | 14.10 ± 0.38 | 13.99 | 13.34 | 217.3 | 18.8 |
| Check stdlib `Algebra/Bundles.agda` | 41.94 ± 4.39 | 40.52 | 39.66 | 678.8 | 29.4 |
| Check one root importing `Data.Nat.Base` | 13.97 ± 0.27 | 13.93 | 13.29 | 216.1 | 18.7 |
| Check eight such roots, one worker | 91.67 ± 1.17 | 91.32 | 90.31 | 1552.2 | 22.6 |
| Check eight such roots, four workers | 31.45 ± 0.77 | 31.30 | 106.66 | 1473.6 | 83.3 |
| Check eight such roots, eight workers | 27.65 ± 1.39 | 27.48 | 146.88 | 1522.3 | 121.2 |
| LSP open and shutdown control | 2.64 ± 0.09 | 2.63 | 2.22 | 38.9 | 7.3 |
| LSP 100 full-text updates with identical bytes | 5.01 ± 0.11 | 4.99 | 4.51 | 99.2 | 11.9 |
| LSP 100 edits to the last definition | 45.75 ± 0.55 | 45.70 | 44.85 | 1094.9 | 19.9 |
| LSP 100 formatting requests on an unchanged document | 2.86 ± 0.09 | 2.85 | 2.42 | 44.1 | 8.7 |

LSP measurements are pipelined session totals. Subtracting the open and
shutdown control gives about 0.43 ms per changed update on this fixture.
This figure is throughput-derived. Interactive latency with a client in
the loop and cold filesystem performance require separate measurements.

Small checks, simple proofs, and formatting cluster near the startup
control. The lossless dump creates 218,656 bytes of text for 7,909 input
bytes and uses 69.0 M instructions with output sent to the null device.

## Where the time goes

**Repeated import checking.** The serial eight-root case executes 7.18×
as many instructions as the single-root case, including startup in both.
Four workers cut wall time to 31.30 ms while still executing about
1.47 billion instructions. The import cache lives in the elaboration session.
Each root goes through [`Check.from_syntax`](../../../../agda-oxide/semantics/check/check.ml#L183),
which makes a session, and its [import cache miss](../../../../agda-oxide/semantics/elab/driver/elab_modules.ml#L379)
reads, lexes, parses, and checks the dependency.

**Document edits.** In the in-process workspace benchmark the byte-identical
updates executed zero scans, parses, and checks. Each changed update
executed all three and allocated 2.09 MiB of OCaml heap on this fixture.
Isolated elaboration and type checking allocated 1.62 MiB, or 78% of
the allocation of a fresh check. [Workspace query dependencies](../../../../agda-oxide/workspace/workspace.ml#L125)
are at document granularity, and [synchronization](../../../../agda-oxide/lsp/sync.ml#L77)
runs both check and lint after each update.

| In-process workload | Median wall (µs/op) | OCaml heap bytes/op |
| --- | ---: | ---: |
| Scan | 98.95 | 273,001 |
| Parse cached tokens | 86.18 | 216,169 |
| Elaborate and type-check cached syntax | 290.64 | 1,703,265 |
| Fresh check | 533.00 | 2,192,449 |
| Changed workspace query | 650.29 | 2,193,450 |
| Byte-identical workspace update | 0.27 | 1.68 |

The stage results are separate batched measurements. Each operation is
normalized within its own batch. The allocation result is distinct from RSS.

**GC and evaluation on a real module.** macOS `sample` captured 1,680
main-thread samples over repeated serial checks of `Algebra/Bundles.agda`.
Five GC leaves account for 690 samples (41%), led by `do_some_marking`.
`Eval.eval` is the largest individual application leaf at 153 samples (9%).
The standard hyperfine run spent 39.66 ms of CPU in 40.52 ms of elapsed wall
time and 2.65 ms in system CPU. Increasing the minor heap to 4M words reduced
the median instruction count from 679.8 M to 576.2 M (15%), and peak RSS grew
from 29.4 to 54.9 MiB. The same change reduced instructions by 8% in the edit
stream but left its wall median effectively flat given the spread, with
peak RSS growing from 19.9 to 55.4 MiB.

**JSON decoding on the reuse path.** During the long byte-identical
update stream, [`Json.read_string`](../../../../lib/json/json.ml#L101) is
the leaf in 320 of 707 main-thread samples (45%). Full-text JSON is decoded
before workspace equality can reuse the existing result. The same leaf was
47 of 1,691 samples (3%) in the changed stream.

**Parallelism.** In a second, reversed sweep on 24 independent 128-definition
modules, four workers took 6.64 ms median with 42.5 MiB peak RSS; eight took
6.50 ms with 55.9 MiB. The first sweep measured 6.05 and 6.32 ms respectively.
The short independent batch has no consistent wall-time gain beyond four
workers, while the import-heavy batch still benefits from additional workers
at a higher memory cost. The parallel distributions have long tails and
some instruction-count outliers. The lower worker counts and the serial
instruction counts are more stable.

## Reproduce

```sh
opam exec --switch=. -- dune build --profile release agda-oxide/bin/agx.exe .x/bench/bench.exe
agx=_build/default/agda-oxide/bin/agx.exe
bench=_build/default/.x/bench/bench.exe
stdlib=.x/fixtures/git/standard_library/src
mkdir -p .tools/reproduce_bottlenecks
fixture=.tools/reproduce_bottlenecks/dependent128.agda
"$bench" fixture > "$fixture"
hyperfine -N --warmup 5 --runs 31 \
  --metrics time_wall_clock:ms,time_cpu:ms,time_system:ms,instructions:M,memory_peak_resident:MiB \
  --export-json .tools/reproduce_bottlenecks/check.json \
  -n startup-help "$agx --help" \
  -n check-dependent "$agx check $fixture" \
  -n check-stdlib-nat "$agx check --include $stdlib $stdlib/Data/Nat/Base.agda" \
  -n check-stdlib-algebra "$agx check --include $stdlib $stdlib/Algebra/Bundles.agda"
"$bench" bench-agda --iterations 100 --warmup 5 --runs 21
```

- The independent batch consists of 24 copies of the generated fixture,
  renaming the header to `Batch00` through `Batch23`. The shared-import
  batch uses `Shared00` through `Shared07`, each with
  `open import Data.Nat.Base using (ℕ)`, `id : ℕ → ℕ`, and `id n = n`.
  Check them in numeric order with `--jobs 1`, `--jobs 2`, `--jobs 4`,
  `--jobs 6`, and `--jobs 8`. The proof fixture declares 32 independent
  identities of type `(A : Set) → A → A` with the body `?`.
- For the LSP cases, send `initialize` with empty capabilities, then
  `didOpen` for `file:///dependent128.agda` at version 1. Use 100
  `didChange` notifications with ascending versions and one full-text
  change each. The changed case alternates the `fixture edited` and
  `fixture` outputs from the bench tool. The formatting stream instead sends
  100 `textDocument/formatting` requests with tab size 2 and spaces enabled.
  End every stream with `shutdown` and `exit`. Frame the UTF-8 JSON bodies
  with `Content-Length` and send the saved stream via hyperfine's `--input`
  to `agx lsp`.
- Run `sample PID 2 1 -mayDie` separately from timing. The Algebra profile
  checks the same module 90 times in one serial invocation with
  `--max-steps 1000000000`. The LSP profiles use 30,000 updates per
  stream. The sample table retains leaf entries reported at least five times.
  The heap sweep passes `--env OCAMLRUNPARAM=s=2M` or `s=4M` to hyperfine
  and verifies each result against the default heap.

[Hyperfine samples](hyperfine_samples.csv) · [Stage samples](stages.csv) ·
[CPU sample counts](cpu_samples.csv)
