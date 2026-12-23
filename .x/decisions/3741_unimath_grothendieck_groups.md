# Check Grothendieck groups in agda-unimath

Record group-theory.grothendieck-groups on its own. Release 056ca4fdf
checked all 69 definitions with the default limits. Reference, cached,
native and projection evaluators gave identical results. The workspace
check at that revision also passed 551 safe specifications and 8,884
native tests.

Agda 2.8.0 accepted the same root in the original audit and in a
second run with the project library. For the second run we exported
the pinned sources and descriptor, reused dependency interfaces and
removed the root interface. The process exited 0 in 52.78 seconds
with 15.07 seconds of user CPU and 1,068,679,168 bytes of peak RSS.

The group-theory index also imports abelianization-groups. An earlier
reference run stopped at the step budget there, at line 176.
Leave both of those paths out of this increment.

See the [replay and cumulative inventory](../bench/history/2026_12_23_unimath_grothendieck_groups/README.md).
