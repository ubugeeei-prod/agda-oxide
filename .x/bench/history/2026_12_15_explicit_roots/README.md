# Library discovery and explicit source roots

## Additional projects

The [previous inventory](../2026_12_15_nested_point/current.txt)
contains 3,094 distinct source files. These [87 additions](additions.txt)
bring the [combined inventory](current.txt) to **3,181 of 9,424 (33.75%)**
across 47 projects. The additions use explicit roots. None depend on
Cubical. Counts with a single Cubical version are 3,128 with v0.9,
3,131 with 2d159b4d and 3,179 with f92da774.

## Results at b2cff1a8

| Project | Files | Automatic discovery | Explicit roots | Also confirmed by Agda | Definitions |
| --- | ---: | ---: | ---: | ---: | ---: |
| [HoTT-Agda](https://github.com/HoTT/HoTT-Agda/tree/1037d82edcf29b620677a311dcfd4fc2ade2faa6) | 341 | 0 | 21 | 21 | 728 |
| [Iowa Agda Library](https://github.com/cedille/ial/tree/f3f0261904577e930bd7646934f756679a6cbba6) | 91 | 0 | 68 | 66 | 1,408 |
| Cedille | 50 | 0 | 0 | 0 | 0 |

HoTT-Agda ships three library descriptors together. IAL has both
`.agda-lib` and `ial.agda-lib` in the same directory. Cedille imports
IAL. Neither library supplies type checking flags in these descriptors.
Both Ag2O and Agda 2.8.0 report a library error on conflicting
descriptors. The [discovery run](discovery.json) and
[explicit run](explicit.json) used the same checker and clean inputs.

```sh
./x corpus --fixture hott_agda --fixture ial --fixture cedille --jobs 4
./x corpus --fixture hott_agda --fixture ial --fixture cedille --jobs 4 --no-libraries
```

Only the last confirmation column contributes to the inventory.
Ag2O checked the original files in place with the manifest include
paths. For the differential check export all tracked Agda sources
from each pinned checkout using `git archive HEAD -- '*.agda'` into
an empty directory. This keeps source contents and paths intact.
Even with `--no-libraries`, Agda 2.8.0 reports conflicting descriptors
in the original checkout before reaching the source.

For each candidate use the corresponding invocation below. ROOT points
to that project's export and FILE to the exported module.

```sh
agda --double-check --no-libraries --without-K --rewriting \
  -i "$ROOT/core" -i "$ROOT/theorems" "$FILE"
agda --double-check --no-libraries -i "$ROOT" "$FILE"
```

Agda rejected IAL's `cruft/int.agda` and `cruft/int-tests.agda`
because their module names disagree with the include root. Both
passed Ag2O's suffix check. Both are excluded. Cedille stopped on
an unsupported termination pragma in IAL.

Rechecking the [confirmed list](definitions.tsv) in one batch per
project on these exports with `ag2o check --diagnostics compact --jobs 1`,
the same include paths and `--eval-mode` set to reference, cached,
native and projection gave identical outputs across modes. HoTT-Agda
reported four instance warnings, IAL none. This establishes source
compatibility with explicit roots. Default project loading remains open.

## Explicit include root check

The comparison used two local Dune builds of `b2cff1a8`, before and after
the explicit include root check. The host was a shared Apple M2 Max running
Darwin arm64 with OxCaml 5.4.0+ox. Each invocation checked all accepted files
for one project in the order listed in `definitions.tsv`, relative to a
directory containing the two source archives.

Both projects used `check --jobs 1 --diagnostics compact --no-libraries
--eval-mode reference`. IAL used `--include source_ial` and paths starting
with `source_ial/`. HoTT used `--rewriting --include source_hott_agda/core
--include source_hott_agda/theorems` and paths starting with
`source_hott_agda/`. No rejected inputs were timed.

Each run started a fresh process under `/usr/bin/time -lp`. After one
warm-up pair (pair 0), five pairs alternated the execution order. All runs
exited successfully with byte-identical stdout and stderr within each
project, including four HoTT warnings. The table gives medians over pairs
1–5. CPU time sums the displayed user and system times for each run.

| Project | Build | Wall (s) | CPU (s) | Peak RSS (bytes) | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| IAL (66 files) | Before | 1.15 | 1.15 | 38,879,232 | 9,084,161,064 |
| IAL (66 files) | After | 1.17 | 1.16 | 40,960,000 | 9,089,822,057 |
| HoTT (21 files) | Before | 1.67 | 1.65 | 77,578,240 | 15,270,988,816 |
| HoTT (21 files) | After | 1.66 | 1.64 | 78,544,896 | 15,278,876,069 |

The guard increased median retired instructions by 0.062% for IAL and
0.052% for HoTT. Median peak RSS increased by about 2.0 MiB and 0.9 MiB
respectively. The timing ranges overlap for both projects.

[Raw samples](pairs.csv) · [Decision 1406](../../../decisions/1406_explicit_module_roots.md)

After this change the same explicit corpus command accepts 66 of 91 IAL files, 21 of 341 HoTT files and 0 of 50 Cedille files. The two excluded IAL files are rejected. The inventory is unchanged.
