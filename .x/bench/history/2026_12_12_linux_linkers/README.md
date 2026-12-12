# Native agx linkers on Linux x64

[Run 48988459583](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48988459583)
used 2f34cc09 on one Blacksmith 32-vCPU Ubuntu 24.04 runner. Use the
[one-off driver](https://github.com/ubugeeei-prod/agda-oxide/blob/2f34cc09/.x/bench/history/2026_12_12_linux_linkers/linkers.ml)
and [workflow](https://github.com/ubugeeei-prod/agda-oxide/blob/2f34cc09/.github/workflows/linkers.yml)
at that revision in a fresh checkout. Both alternative linkers came
from the locked nixpkgs. OxCaml 5.4.0+ox used GCC and Dune's development
profile with 16 jobs and the Dune cache disabled.

| Median wall time | GNU ld 2.46 | mold 2.41.0 | Wild 0.8.0 |
| --- | ---: | ---: | ---: |
| Fresh Dune directory, 3 rounds | 7.539 s | 7.528 s | 7.531 s |
| Remove only agx.exe, 12 rounds | 487.84 ms | 468.33 ms | 426.37 ms |
| Executable bytes | 20,361,904 | 21,309,848 | 20,047,812 |

[Raw times](times.csv) include a discarded warm-up per linker. Rotate
the starting linker every round. Time the complete Dune invocation for
`agda-oxide/bin/agx.exe`, including startup and dependency checks. Reuse
the Cargo target directory in all rounds. Fresh Dune builds still compile
the bridge. Relinks use the warm-up directory with only the executable
removed. No source recompilation is requested in the relink case.

Use the normal compiler driver, passing a private linker directory via
`OCAMLPARAM=_,ccopt=-B<directory>/`. Check ELF .comment for the selected
alternative after every build. All 48 builds returned identical output
for the identity and nat checks (2 and 6 definitions). This is a smoke
check only. The experiment covers one executable on Linux x64. It does
not measure all test executables or the Darwin build.

Wild saved 61.47 ms (12.60%) per relink and mold saved 19.51 ms (4.00%).
The clean-build median shifts were smaller than the within-linker spreads.
Wild warned that GCC's liblto_plugin.so was unsupported.
[Decision](../../../decisions/0878_linux_linkers.md)
