# Exercise shared applications with colliding shapes

The [decision](../../../decisions/3514_shared_application_collisions.md)
retains the direct table at `3499d90a5` (A). The trial (B) retained
up to eight completed applications per bucket, with the most
recent admission first. Only visits with at least four application
misses including the root were admitted. Both builds used the
same new regression and the same 512-application threshold.

The [fresh processes](controls.tsv) ran in A B B A order per input,
one job at a time with `OCAMLRUNPARAM=o=25` and release builds.
The rename suite passed the same 57 cases. For the four pinned roots
the reference evaluator used the manifest includes, compact output
and default limits. The output matched within each group.

The circle used 10.7% less user CPU but 17.4% more peak RSS.
Substitution used 1.7% more user CPU. Bases retired slightly more
instructions and used 8.4 MB more peak RSS. No trial result adds to
package coverage.

| Control | Mean user s before | Mean user s after | Retired instructions | Peak RSS change in bytes |
| --- | ---: | ---: | ---: | ---: |
| Rename suite | 0.290 | 0.220 | -40.04% | +131,072 |
| Substitution | 1.740 | 1.770 | -0.32% | +180,224 |
| Function-universe | 3.145 | 3.110 | -0.51% | -3,620,864 |
| Bases | 2.800 | 2.790 | +0.06% | +8,355,840 |
| Circle | 58.005 | 51.795 | -18.41% | +451,575,808 |
