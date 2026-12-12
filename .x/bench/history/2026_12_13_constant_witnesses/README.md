# Constant instance witnesses

Compare the c98e88a5 development executable and the
[instance comparison](../../../decisions/0954_constant_instance_witnesses.md)
on Darwin arm64 with OxCaml 5.4.0+ox. Copy the first 108 lines of the
standard-library v2.4 System/FilePath/Posix.agda source to PosixPrefix.agda
and change its module name to PosixPrefix. The input exercises coercions
before the first ambiguity. Both executables checked six definitions
with identical output. Time fresh processes under `/usr/bin/time -lp`
with `agx check --include <src> PosixPrefix.agda`. Discard a warm-up
pair, then alternate order over [seven pairs](checks.csv).

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.13 | 0.13 |
| User seconds | 0.11 | 0.11 |
| Peak RSS bytes | 37,732,352 | 37,732,352 |
| Retired instructions | 1,073,573,676 | 1,073,973,620 |

Instructions rose 0.037%. Wall time and peak RSS were unchanged.
On the original files all four evaluators gave identical results for
System.FilePath.Posix (10 definitions), System.Directory (44),
System.Process (6), System.Environment (8), System.Clock (18) and
Test.Golden (73). Only System.Clock already passed at c98e88a5.
