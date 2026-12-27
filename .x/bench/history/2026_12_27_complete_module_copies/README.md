# Module copies that are complete at once

Release builds, one job per process and the default step budget of 100 million. The
base is `23b430c2e`.

Two index files of TypeTopology now check. Their modules passed alone, but not after the
other imports of the index. The checker now
[completes the copies of a module at once](../../../decisions/3877_complete_module_copies.md)
and stops listing metavariables when it knows all of them.

| Module | Base | Now | Time | Peak memory |
| --- | --- | --- | ---: | ---: |
| `Locales/index` | exhausted in `PatchIsStone` at 70:8 | checks | 24.9 s | 1.4 GB |
| `DedekindReals/index` | exhausted in `Extension` at 702:30 | checks | 17.2 s | 1.3 GB |

With `--max-steps`, which limits every imported module as well, `Locales/index` passes at
80 million steps and not at 70 million. `DedekindReals/Extension` alone passes at 90
million; before it needed more than 90 million. `DedekindReals/index` passes at 100
million and not at 90 million, so its margin is small.

## Regressions

Every module was checked in its own process on 32-vCPU testboxes, all on the final
build. No recorded module is lost.

| Modules | Result |
| --- | --- |
| Recorded modules of the additional projects, except the two Cubical ones | all pass |
| Cubical Mini and Cubical Categorical Logic | the same 545 of 546 and 91 of 93 as [before](../2026_12_27_large_local_types/README.md#regressions) |
| Upstream Cubical `f92da774`, 1,257 files | the same 1,073 pass: 1,058 within 480 s, and 15 more with five jobs and a limit of 1,500 s |
| Agda standard library, agda2hs | 1,187 of 1,187 and 103 of 103 |
| agda-categories | the same 501 of 502 |

Two literature modules of agda-unimath ran out of memory next to 25 other checks and
pass with five jobs.

## Counts

[Two modules](additions.txt) bring the [cumulative count](current.txt) of the 47
additional projects to **6,657 of 6,739** (98.78%), or 70.64% of all 9,424 files. The
[52 pinned projects](projects.tsv) reach 8,630 of 12,343 (69.92%).
TypeTopology reaches 1,029 of 1,035.
