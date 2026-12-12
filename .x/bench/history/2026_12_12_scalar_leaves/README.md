# Returning checked scalar leaves

The fixture in `jit_trial` defines `F false = Nat`, `F true = Bool`,
`main false = 42` and `main true = false`. Both variants verify the tag
and value on every call. Release builds use pinned OxCaml 5.4.0+ox on
Darwin arm64, macOS 26.0. The baseline is `9cc34da5` with the same
benchmark driver. The source, compiler flags and visit limits match.

## In-process measurements

The table reports median batch means from twelve paired rounds after one
discarded round. Variant and workload order reverse on successive rounds.
Times include result comparison. Allocations are OCaml heap bytes per
operation rounded to the nearest byte. The batch row includes all 64 calls.
The scalar and vector reuse rows operate on a retained handle.

| Workload | Iterations per batch | Before ns | After ns | Before B | After B |
| --- | ---: | ---: | ---: | ---: | ---: |
| `prepare` (fresh session, prepare and call) | 2,048 | 4,782 | 111 | 696 | 616 |
| `lookup` (warm prepare and call) | 1,000,000 | 13.02 | 10.52 | 32 | 16 |
| `reuse` | 2,000,000 | 11.22 | 8.98 | 16 | 0 |
| `scalar-batch` (fresh session, prepare and 64 calls) | 2,048 | 5,718 | 594 | 1,704 | 616 |
| `scalar-source` (fresh source check, session, prepare and call) | 128 | 206,095 | 192,667 | 784,977 | 784,897 |
| `known` (known-index specialization and interpretation) | 65,536 | 93.43 | 95.94 | 400 | 384 |
| `interpret` (retained residual) | 2,000,000 | 9.01 | 8.92 | 0 | 0 |
| `vector-head` (rebind changing heads and call) | 250,000 | 17.79 | 16.76 | 80 | 72 |
| `vector-reuse` | 1,000,000 | 15.87 | 14.63 | 0 | 0 |

The fresh and warm prepared scalar paths improved in all twelve pairs.
Known-index specialization saved 16 B but took longer in eight pairs.
The `scalar-source` result includes checking the small fixture in the reference
evaluator. [Raw batches](bench.csv)

## Fresh command-line processes

`agx run --arg` uses known-index specialization. Each sample includes process
startup, reading and checking the source, execution and output. After one
discarded round, 31 pairs per Boolean alternated order and checked the
printed result. For false, the medians were 4.642 and 4.672 ms, with the
candidate faster in 13 pairs. For true they were 4.638 and 4.650 ms, with
the candidate faster in 19 pairs. These measurements show no consistent
fresh CLI speedup. [Raw process times](cli.csv)

## Replay

Use separate checkouts of the baseline and the revision introducing this
record. Copy the candidate's `.x/bench/bench.ml` to the baseline. Build
`.x/bench/bench.exe` and `agda-oxide/bin/agx.exe` with
`dune build --profile release` in both checkouts. Run each table row with
`_build/default/.x/bench/bench.exe jit-trial WORKLOAD ITERATIONS`.
For the process comparison, save the `header` and `family` strings from
`jit_trial` together as `trial.agda` and run
`_build/default/agda-oxide/bin/agx.exe run --arg false trial.agda` and
the corresponding true command. The expected outputs are `42` and `false`.
