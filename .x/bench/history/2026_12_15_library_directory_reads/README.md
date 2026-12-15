# Walking to an Agda library from sibling modules

On an Apple M5 Pro with macOS 26.4.1, build the release profile
of `agda-oxide/bin/ag2o.exe` at `49f3c9bc5` (49) and with the
[per-root directory cache](../../../decisions/1922_library_directory_reads.md)
(cp). Both builds used OxCaml 5.4.0+ox and Dune 3.22.2. In a fresh
process run `check --jobs 1 --diagnostics compact --include std/src`
on each module path under std/src. For Categories.Morphism add
`--include cat/src` and supply cat/src/Categories/Morphism.agda.

Run once per build as sample zero, then alternate order across six
pairs. The CSVs retain the warmups. Use macOS `/usr/bin/time -lp`.
All exits were zero. For each root, stdout was identical across the
two builds throughout each run. The shared host also ran upstream
Agda checks. Elapsed time has 10 ms resolution.

* [Sources](sources.csv) uses only the src trees from the standard
  library at 2a5a0dec and agda-categories at 02be9337. There is no
  enclosing .agda-lib. Discovery walks to the filesystem root.
  This cost depends on the depth and size of the parent directories.
* [Packages](packages.csv) uses std and cat symlinks to the two pinned
  checkouts including their .agda-lib files. Discovery stops earlier.

Each cell gives the before and after medians excluding sample zero.
Instructions are in billions.

| Module | Sources (s) | Sources instructions | Packages (s) | Packages instructions |
| --- | ---: | ---: | ---: | ---: |
| Data.Nat.Properties | 0.37 → 0.29 | 3.98 → 2.97 | 0.330 → 0.325 | 3.05 → 2.97 |
| Data.Fin.Properties | 0.46 → 0.38 | 4.88 → 3.82 | 0.380 → 0.370 | 3.90 → 3.80 |
| Data.Nat.DivMod | 0.53 → 0.45 | 5.52 → 4.36 | 0.465 → 0.425 | 4.44 → 4.34 |
| Data.List.Properties | 0.86 → 0.68 | 6.74 → 5.48 | 0.640 → 0.645 | 5.57 → 5.44 |
| Categories.Morphism | 0.25 → 0.17 | 1.98 → 1.33 | 0.155 → 0.140 | 1.39 → 1.33 |

Data.List.Properties took 5 ms longer in the package medians, and
its median user time rose from 0.575 to 0.600 seconds. Its median
peak RSS rose by 752 KiB in the source run. The most consistent
improvement is the reduction in instructions spent finding libraries.
