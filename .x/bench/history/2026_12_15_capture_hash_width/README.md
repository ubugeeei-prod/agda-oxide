# Captured graph hash width

[Decision 1937](../../../decisions/1937_capture_hash_width.md) compares
the original 128-node bucket hash with a 32-node hash on pinned OxCaml
5.4.0+ox on Apple Silicon. Both ordinary builds use `cfa0a1614` as their
base. Check the unchanged TypeTopology inputs with
`agx check --jobs 1 --eval-mode reference --diagnostics compact --include ROOT INPUT`.
Use the default 100-million-step budget. Each pair used identical
standard output, diagnostic output and exit status.

[Process samples](samples.tsv) alternate baseline and candidate in ABBA
groups with a BAAB repeat for Slice and Rationals. User time in seconds
and a separate Darwin `time -lp` [hardware-counter pair](instructions.tsv)
were recorded on the shared host.

| Original input | User time before | User time after | Instructions before | Instructions after |
| --- | ---: | ---: | ---: | ---: |
| `Slice/Family.lagda`, resource error | 6.3439 | 3.8947 | 74,598,240,833 | 45,282,777,443 |
| `UF/Pushouts.lagda`, 89 definitions | 1.5340 | 1.5107 | 13,310,279,011 | 13,244,066,472 |
| `UF/SequentialColimits.lagda`, 190 definitions | 1.9681 | 1.9671 | 17,575,016,009 | 17,435,221,312 |
| `Rationals/Type.lagda`, 132 definitions | 3.7475 | 4.1197 | 43,253,768,154 | 43,242,901,468 |

The Rationals pairs varied from a 1% improvement to a 22% increase in user
time. Its instruction pair differed by 0.03% and the diagnostic builds
reported the same number of steps. The exploratory [hash-width sweep](sweep.tsv)
used a temporary build with a configurable width and reported remaining
steps after successful checks. Both ordinary builds also retain the same
typing diagnostic in `Cubical/Foundations/Equiv/Properties.agda` when
checking the [previously measured GroupPath prefix](../2026_12_14_capture_eviction/README.md).

The ordinary baseline binary SHA-256 is
`3e389848178811bda47e7e29e0ed03208ac3671ccd7237e84178da9e47b2a99a`.
The ordinary candidate binary SHA-256 is
`89acf9370aef1650b3e0662c55974c819c018fcbc924ebd5b6ed96f517c5f332`.

## Recheck on December 16

On `8d89c4b1c`, build `agda-oxide/bin/agx.exe` with the pinned compiler
using `dune build -j 2`. Compare the original with the 32-node change
alone. Use the same command and the unmodified TypeTopology checkout at
`db9692d2733ffa5dca6256b6ad35e61cc53ccce3`. The [four alternating
pairs](current.tsv) per input record Darwin `time -lp` results from fresh
processes. Standard output, standard error and exit status matched
within every pair.

| Input | Median user s, base / narrow | Median retired instructions, billions, base / narrow |
| --- | ---: | ---: |
| Slice/Family | 6.375 / 3.850 | 74.600 / 45.174 |
| UF/Pushouts | 1.625 / 1.570 | 13.313 / 13.235 |
| UF/SequentialColimits | 2.000 / 1.990 | 17.494 / 17.351 |
| Rationals/Type | 4.480 / 4.340 | 43.044 / 43.038 |

The shared host had other builds running. The first Family run took
8.43 seconds wall time with the change and 7.42 without it. Each of
the next three pairs had a lower wall time with the change. The small
instruction differences on successful checks do not establish a
general speedup.

[Pushouts step limits](pushouts.tsv) use the same ordinary binaries
with `--max-steps`. The last failing and first successful budgets were
5,210,344 and 5,210,345 originally and 5,212,814 and 5,212,815 with
the shorter hash. This additional cost of 2,470 steps agrees with the
earlier sweep. Both ordinary binaries exhausted the default budget for
Family. Agda 2.8.0 with `--safe --without-K --no-default-libraries
--ignore-interfaces` accepted Family including UF.Size on a fresh
archive of the pinned package. Neither file counts as a coverage gain.
