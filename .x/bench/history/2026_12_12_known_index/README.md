# Known Boolean indices and deferred natural results

A checked family maps `false` to Nat and `true` to Bool. The existing JIT
computes and retains both answers. The trial pins the same snapshot, checks
both branches, and retains a delayed computation for a Nat expression whose
intermediates have a static range bound. The first request for the Nat forces
and memoizes it. Bool results and literal Nat results are available immediately.
The trial uses the ordinary interpreter for dispatch. Only the scalar runtime
path participates. [Decision and bound rules](../../../decisions/0808_known_index_demand.md)

## Work and time

The arithmetic arm starts at 42 and applies `((previous * 2) - initial) + 0`
twenty times through checked definitions. The other arm returns `false : Bool`.
Each row includes one fresh preparation from the same checked source and all
calls in that row. Times are medians of ten batch means in nanoseconds per
sequence. Allocation is OCaml bytes per sequence.

| Requested inputs | Eager ns | Demand ns | Eager B | Demand B | Exact Nat operations, eager / demand |
| --- | ---: | ---: | ---: | ---: | ---: |
| `true` once | 1,408 | 1,684 | 424 | 440 | 60 / 0 |
| `false` once | 1,389 | 2,982 | 424 | 496 | 60 / 60 |
| `true` 64 times | 1,718 | 2,031 | 424 | 440 | 60 / 0 |
| 64 alternating, starting with `true` | 1,551 | 3,181 | 424 | 496 | 60 / 60 |

Both implementations spend one visit on the Bool arm. Eager spends 222
visits on the Nat arm. Demand spends 222 on admission, including 60 bound
operations, and another 222 on the first Nat request. Later calls spend
zero HIR visits. With both plans already warmed, the alternating 64 calls
took 160 ns eager and 244 ns on demand, with zero bytes per call after
rounding. [Work counters](work.csv) · [Timing and allocation samples](samples.csv)

For the literal control, preparing and selecting `true` once took 92 ns eager
and 89 ns on demand (424 and 368 B). For `(max_int - max_int) + 42`, the
conservative width of the addition triggered exact admission. The result was
42. Preparing and selecting `true` took 113 ns eager and 761 ns on demand.
There were seven visits each for the conservative check and exact fallback.

Timing a fresh source check, preparation and one `true` call in process took
291 µs eager and 289 µs on demand for the arithmetic program. For a fresh
`agx run --arg true -` process the medians were 6.88 and 6.51 ms. The trial
was faster in 12 of 20 process pairs and the ranges overlapped. With `false`
the medians were 6.51 and 6.40 ms. These whole-program samples do not
establish a speedup. [Fresh process samples](cli.csv)

## Correctness controls

- Agda 2.8.0 checked `main false ≡ 42` and `main true ≡ false` by `refl`
  for the literal, arithmetic and range-fallback sources, under `--safe --without-K`.
- The trial's JIT suite compared either orientation of the result family,
  small addition, saturating subtraction and multiplication, snapshot reuse
  across edits, and refusal of an ill-typed branch. It also ran the existing
  10,080 Nat and 3,250 Bool witnesses. The scalar, vector, CLI and AOT suites
  passed, including the Boolean-constructor rewrite guard.
- The original and trial CLI produced byte-identical stdout, stderr and exit
  status for both indices on seven controls. Literals, the range fallback and
  an exact 256 visits succeeded. An unsupported postulate, an ill-typed branch
  and intermediate overflow before multiplication by zero failed with status 1.
  The 257-visit input failed with status 3.

## Reproduce

Both executables used `c4bb382e`, the pinned OxCaml 5.4.0-ox9 and Dune
3.22.2+ox release profile on an Apple M4 Max, macOS 26.0 arm64. Apply
[the harness](baseline.patch) to a clean checkout for the eager executable.
Apply the same harness and then [the candidate](candidate.patch) in a second
checkout. Use the workspace switch in both. In each checkout run
`dune build --profile release trial/known_index.exe agda-oxide/bin/agx.exe`.
The candidate's known scalar CLI path exercises admission followed by demand.
The existing symbolic and vector paths remain the controls.

Run `_build/default/trial/known_index.exe round eager 1` in the first checkout
and `_build/default/trial/known_index.exe round demand 1` in the second.
Repeat for rounds 2 through 10, reversing executable order each round.
The harness reverses workload order every other round. Each operation checks
the tagged output. Each batch gets one warmup and a full major collection
before timing. The three scopes include a fresh source check (`full`), a new
plan from checked source (`prepare`), and calls to a retained and warmed plan
(`warm`). Input construction is outside the timed regions.

For work counts, additionally apply [the instrumentation](counters.patch) to
the candidate and rebuild. Run `_build/default/trial/known_index.exe work
demand arithmetic alternate 64`, or replace `demand` with `eager`. Sum
the emitted visit counts and count each arithmetic or width operation.
Timed binaries contain no work counters. For process timings, feed the
harness's `source arithmetic` output to each uninstrumented CLI over stdin.
Discard one warmup pair per index and alternate order for twenty rounds.
