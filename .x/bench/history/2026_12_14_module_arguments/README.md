# Module argument grouping

Build `agda-oxide/bin/ag2o.exe` from 79dceb53 (base1210) and with the
[module argument change](../../../decisions/1210_module_arguments.md)
(fix1210b). These [samples](controls.csv) use OxCaml 5.4.0+ox on
Apple Silicon macOS, agdarsec 28c5233 and standard-library 2a5a0dec0.

Run `/usr/bin/time -lp ag2o check --diagnostics compact --include A --include S FILE`
where A is the agdarsec source root and S is the standard-library
source root. Alternate revision order across five pairs in fresh
processes and compare successful stdout byte for byte. Both inputs
matched on every pair.

| Input | Definitions | Median wall s before / after | Median user s before / after | Median peak RSS bytes before / after |
| --- | ---: | ---: | ---: | ---: |
| S/Data/Nat/Primality.agda | 97 | 1.62 / 1.48 | 1.29 / 1.28 | 178,651,136 / 178,864,128 |
| A/Text/Parser/Monad.agda | 162 | 1.15 / 1.17 | 0.95 / 0.97 | 143,982,592 / 144,064,512 |

Monad includes a standalone argument that can also serve as an
operator part. Its median user time increased by 0.02 s. Both
modules used slightly more peak memory. Wall times varied considerably
with concurrent work, so the timings support no speedup claim.

Separate one-off runs of the four affected agdarsec modules previously
stopped at the arity check. Each now completes, so the wall times
cover different amounts of work.

| Module | Definitions after | Wall s before / after |
| --- | ---: | ---: |
| Text.Parser | 184 | 2.68 / 2.14 |
| Text.Parser.Polymorphic | 107 | 1.42 / 1.35 |
| Text.Parser.IO | 2 | 2.18 / 1.44 |
| Text.Parser.Polymorphic.IO | 104 | 1.55 / 1.48 |
