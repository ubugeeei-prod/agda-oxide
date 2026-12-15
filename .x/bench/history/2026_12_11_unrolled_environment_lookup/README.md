# Unrolled environment lookup

Compare two builds of the same checkout that differ only in
[`Term.lookup`](../../../../agda-oxide/semantics/core/term/term.ml), which
finds a de Bruijn index in an evaluation environment. The base contains
the uncommitted scope changes measured separately; both use the pinned
OxCaml `5.4.0-ox9` development build of `agda-oxide/bin/agx.exe` on an
Apple M5 Pro with macOS 26.4.1. The fixtures are pinned at standard
library `2a5a0dec` and agda-categories `02be9337`.

A 30-second CPU sample of checking `Categories/2-Category.agda` from
agda-categories attributed 3,282 of about 18,000 main-thread samples to
`Term.lookup`, the most frequent leaf. Copying record-heavy signatures
through module applications evaluates under deep environments. The
lookup now skips four list cells per iteration and resolves the last
four directly. Every index, including negative and out-of-range ones,
gives the same value or the same internal error; a new case compares
all indices for environments of length 0 to 13.

Each observation runs `agx check --jobs 1 --diagnostics compact --color
never` with the standard library include, and the agda-categories
include for that workload, in a fresh process. Pairs alternate build
order and every pair produced identical stdout, diagnostics, and exit
status. The agda-categories module exits 1 with the same diagnostic in
both builds. macOS `/usr/bin/time -lp` supplies user CPU time, retired
instructions, and maximum RSS. The host load average was between 60 and
80, so wall time is unreliable and only kept in the samples.

| Workload | Pairs | Instructions M, before / after | User CPU s, before / after | RSS MiB, before / after |
| --- | ---: | ---: | ---: | ---: |
| `Categories/2-Category.agda` | 3 | 39,750.5 / 37,231.4 | 4.30 / 4.06 | 377.1 / 377.0 |
| `Data/Nat/Properties.agda` | 6 | 3,751.9 / 3,728.4 | 0.52 / 0.53 | 94.7 / 94.8 |

The table reports medians. The agda-categories check retired 6.3% fewer
instructions and used 5.6% less user CPU; neither range overlaps. The
standard-library check retired 0.6% fewer instructions, with overlapping
user CPU ranges at the 10 ms resolution of the timer.
[Samples](samples.csv)
