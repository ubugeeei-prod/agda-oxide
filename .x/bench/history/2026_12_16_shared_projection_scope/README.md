# Projected operations in a shared outer scope

Apple arm64, OxCaml 5.4.0+ox. Use the pinned equality project
`efb85fca746f2164fd345c0ef3345f0167980d3f`. In a scratch copy preserve
the library file and imports, taking lines 1–1501 of `src/Equality.agda`
as module and file `EqualityPrefix`. Compare the partial map fix
(`337e5fa3` on main) with the additional projected argument restriction,
using the same detached build base for both executables. Each fresh
native process runs `check --diagnostics compact --jobs 1 --eval-mode
reference --include <src> <src>/EqualityPrefix.agda` under
`/usr/bin/time -lp`. All four reported identical stdout with 358 definitions
and the same private open warning.

| Run | Wall seconds | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: |
| Before | 0.28 | 56,475,648 | 2,798,852,319 |
| After | 0.27 | 56,524,800 | 2,793,515,133 |
| After | 0.27 | 56,377,344 | 2,793,243,419 |
| Before | 0.26 | 56,295,424 | 2,791,609,379 |

Mean wall time was unchanged. Mean retired instructions fell 0.07% and
peak RSS rose 48 KiB. This short comparison does not establish a speedup.

For compatibility, extending the prefix through line 2187 as
`EqualityMore` checked 396 definitions in reference, cached, native and
projection modes. The original progressed from 1628 to 2211. Agda 2.8.0
accepted the full module with package flags. The local specification
passed `agda --no-libraries --double-check` and Ag2O checked 95 definitions.
The native unify, heads and elab suites and lint alias passed.
