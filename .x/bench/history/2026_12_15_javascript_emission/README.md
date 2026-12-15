# JavaScript emission with separate naming and runtime modules

Build `ag2o.exe` with one Dune job on arm64 macOS, Apple M5 Pro,
OxCaml 5.4.0+ox. Compare `76c220abf` with the split. Each process runs
`ag2o build --target js -o fields.mjs sample.agda` under
`/usr/bin/time -lp`, including checking and writing both files. Run a
warmup for each binary and ten interleaved samples per binary.

The input starts with `module sample where` and
`open import Agda.Builtin.Nat using (Nat; _+_)`. For decimal N from
0 through 1023 append two lines, `field-N : Nat → Nat` and
`field-N x = x + N`. All runs match the baseline's 121,337 JavaScript
bytes and 50,587 declaration bytes.

| Median | Original | Split |
| --- | ---: | ---: |
| Wall seconds | 0.04 | 0.04 |
| Peak resident bytes | 25,911,296 | 25,993,216 |
| Retired instructions | 313,394,621 | 313,411,920.5 |

Peak resident memory increased by 80 KiB at the median. The elapsed
times have hundredth-second resolution and cannot resolve small changes.

[Raw samples](samples.csv) · [Decision](../../../decisions/1668_javascript_emission.md)
