# Recheck discarded captures of reduced record fields

The release at 46482acfc rejected Tactic/Sigma-cong at 157:8 when
an instance projection had already reduced to a helper. It stopped
the replay after 12 successes in the ordered Equality batch. With
this change the same source reaches a distinct comparison at 478:7,
also seen in earlier builds. The [historical success](../2026_12_19_equality_sigma_cong/README.md)
has not yet been reproduced. No path is added to the inventory.

Agda 2.8.0 with double checking and this build accept the reduced
field and its reflexivity proof. They reject changing the result from
2 to 1. A postulate retaining the withheld argument still fails closed.
Lint and 1,512 named cases passed, including the reflection differential.

The [Tactic.By runs](tactic.tsv) compare the prior release with this
change. Both checked 377 definitions. Mean user CPU increased from
5.1600 to 5.1975 s and maximum RSS decreased from 470,663,168 to
470,646,784 bytes. The [Function-universe runs](controls.tsv) checked
1,495 definitions. Mean user CPU decreased from 3.0125 to 2.9875 s
and maximum RSS from 278,134,784 to 278,102,016 bytes. Both controls
used one reference worker with compact diagnostics under mixed load.
