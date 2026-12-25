# Names of a solution before its types

Release builds, one job per process and the default step budget of 100 million. The
base is `eb2cfca2a`.

Seven modules of Equality now check.

- [Read the names of a solution](../../../decisions/3315_long_erasure_walks.md#read-the-names-first)
  before following its types. This applies under `--erasure`.
- [Check an applied generalizable variable](../../../decisions/3874_generalizable_functions.md)
  after its type is known.
- [Keep the name of a relation](../../../decisions/2276_stuck_projections.md#compare-the-arguments-of-a-known-records-field)
  in the type of an application whose operands are still held. This adds no module.

| Module | Base | Now |
| --- | --- | --- |
| `Container` | exhausted at 461:10 | checks within 40 million steps |
| `Container/List` | exhausted in `Container` | checks, once `lkup` waits for its type |
| `Container/Stream`, `Tree`, `Tree-sort`, `Tree-sort/Example` | exhausted in `Container` | check |
| `Quotient/Families-of-equivalence-classes` | exhausted at 779:5 | checks |

Of the last 400 stack samples before `Container` stopped, 372 were in the erasure check
of solutions. A small module whose solution has an argument of a type that takes
1,000 steps to compute needs 1,069 steps instead of 2,070, and 1,063 without
`--erasure`.

`Univalence-axiom/Isomorphism-is-equality/More/Examples` still runs out of steps, now at
199:5 instead of 196:5.

`Categories/Diagram/End/Fubini` in agda-categories also runs out, at 94:16. The last
measurement stopped at 98:16.

## Regressions

Every module was checked in its own process on 32-vCPU testboxes, all on the final
build. No recorded module is lost.

| Modules | Result |
| --- | --- |
| Recorded modules of the additional projects, except the two Cubical ones | all pass |
| Cubical Mini and Cubical Categorical Logic | the same 545 of 546 and 91 of 93 as [before](../2026_12_25_named_fields/README.md#regressions) |
| Upstream Cubical `f92da774`, 1,257 files | the same 1,073 pass: 1,067 within 480 s, and 6 more with fewer jobs and a limit of 1,500 s |
| Agda standard library, agda2hs | 1,187 of 1,187 and 103 of 103 |
| agda-categories | the same 501 of 502 |

Three modules of agda-unimath ran out of memory next to 24 other checks and pass
alone. `ModesMulti` of licata_hott passes with `--rewriting`, as recorded.

An earlier build let an application wait without making its variables. It broke 32
recorded modules of Equality through `Modality/Basics`, which names its hidden
arguments. The decision explains the order that the final build keeps.

## Counts

[Seven modules](additions.txt) bring the [cumulative count](current.txt) of the 47
additional projects to **6,646 of 6,739** (98.62%), or 70.52% of all 9,424 files. The
[52 pinned projects](projects.tsv) reach 8,619 of 12,343 (69.83%).
