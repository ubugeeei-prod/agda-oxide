# 3514. Exercise shared applications with colliding shapes

Samples from the [circle check](3512_hott_intro_circle.md)
showed repeated application visits in `Rename.free_variables`.
Exercise distinct terms built by exchanging two shared subtrees.
Their shallow shapes coincide. Visiting the same application
under a binder must still contribute the correct free slot.
Assert the exact list, including the order in which new slots
are accumulated.

Keep the [direct table](3497_shared_free_variables.md). Bounded
lists of eight entries saved work but cost another 452 MB of peak
resident memory on the circle. Can we instead keep the completed
arguments of a blocked projection when collecting its support? See the
[measurements](../bench/history/2026_12_22_shared_application_collisions/README.md).
