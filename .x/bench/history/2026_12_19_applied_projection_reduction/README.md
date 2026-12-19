# Reduction of applied projections

[Returning the rigid projected head](../../../decisions/2782_applied_projection_reduction.md)
lets the pinned Order.Base derivation finish. The next rejection
moves from line 167 to the function action on line 191. No new
package success is claimed. The native macro suite passed 147
cases and the other nine focused suites passed.

The [ABBA ABBA control](controls.tsv) compares 061ac4407 (A)
with this change (B). All eight fresh one-job release reference
checks of Cat.Univalent returned 287 definitions under default
limits. Mean user time changed from 6.170 to 6.160 seconds and
maximum peak RSS from 402,341,888 to 401,489,920 bytes during a
concurrent replay.
