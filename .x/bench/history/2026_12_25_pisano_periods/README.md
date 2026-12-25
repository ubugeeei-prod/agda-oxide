# Short calls compared by their arguments, finished stores settled once

Release builds, one job per process and the default step budget of 100 million. The
base is `6d265988a`.

`elementary-number-theory/pisano-periods` in agda-unimath used up its budget at
210:5, in the first proof about pairs of Fibonacci numbers. Two costs are gone:

- [Conversion](../../../decisions/3813_shallow_deferred_inspection.md#narrower-and-deeper-calls)
  now tries the arguments of short calls, and of calls up to seven levels deep,
  before it unfolds both sides.
- [Settlement](../../../decisions/3715_settled_meta_prefix.md) no longer reads a
  solution back when no metavariable is left open.

| Build | Result |
| --- | --- |
| Base | exhausted at 210:5 |
| Arguments first | exhausted at 242:12, and also with 200 million steps |
| Arguments first, one settlement per store | checks in 139 s with a peak of 11.9 GB |

The new build still exhausts 98 million steps, at 250:15. The margin is below two
percent, so a small increase in cost would lose these modules again.

## Regressions

Every module was checked in its own process on 32-vCPU testboxes. No recorded module
is lost.

| Modules | Result |
| --- | --- |
| Recorded modules of the additional projects, except the two Cubical ones | all pass |
| Cubical Mini and Cubical Categorical Logic | the same 545 of 546 and 91 of 93 as [before](../2026_12_25_open_sums/README.md#regressions) |
| Upstream Cubical `f92da774`, 1,257 files | 1,073 pass: 1,060 within 480 s, and 13 more with fewer jobs and a limit of 1,200 s |
| Agda standard library, agda2hs | 1,187 of 1,187 and 103 of 103 |
| agda-categories | the same 501 of 502 |

## Counts

[Six modules](additions.txt), `pisano-periods` and five that import it, bring the
[cumulative count](current.txt) of the 47 additional projects to **6,635 of 6,739**
(98.46%), or 70.41% of all 9,424 files. agda-unimath reaches 3,068 of 3,071. The
[52 pinned projects](projects.tsv) reach 8,608 of 12,343 (69.74%).
