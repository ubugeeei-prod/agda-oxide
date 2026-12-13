# Projecting record compositions

The [25 new files](added.txt) in Cubical f92da774 passed agx check
with the checkout as the include root, reference evaluation, one job,
compact diagnostics and default limits. Check each path separately.
Elements.Properties exhausted a resource budget following Elements and
TwistedArrow in one process, then passed on its own (14 definitions).
Agda 2.8.0 verified the ordered imports in Checked416 with the
[ordinary flags](../2026_12_13_reflected_set/README.md), SHA-256
`137f29b827c72467ce689eb8931d8c1dfed4360a4dcceb66468656b4c1b5dfa9`.
agx also passed that importer in one process (one job, default limits,
empty stderr). The [652 unique paths](checked.txt) include the
[previous 627](../2026_12_13_strict_descent/README.md).

[Projection under transport and composition](../../../decisions/1079_record_composition.md)
unblocks the 96 definitions in Categories.Instances.Sets, including
univSetβ. Profunctor.Base adds 568 definitions. Presheaf.Properties
still has an unsolved implicit argument on line 49. KanExtension and
EilenbergMoore require `--lossy-unification`.

Core, elaboration, mixfix and feature tests passed. The four evaluation
modes matched Agda on two positive and three negative controls and
replayed all 103 agda2hs and 171 pinned Cubical successes with identical
output.

## Equal-output control

Follow the [alternating procedure](../2026_12_13_level_sums/README.md)
with HITs.FiniteMultiset.Properties and HITs.S2.Base on Apple Silicon
macOS, one job and reference evaluation. Each of the
[eight pairs after warmup](pairs.csv) agreed on 52 and 4 definitions.
Other corpus checks ran concurrently.

| Median | Wall (s) | User (s) | Peak RSS (bytes) | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 0b63e249 | 1.130 | 1.035 | 131,031,040 | 7,622,679,424 |
| Record projection | 1.175 | 1.060 | 130,990,080 | 7,624,745,089 |

Wall time rose 4.0%, user time 2.4% and instructions 0.03%.
The reason to keep this change is the new source coverage.
