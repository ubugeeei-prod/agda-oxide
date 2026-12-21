# Inspect earlier solved applications during termination checking

The [ABBA controls](controls.tsv) compare the release at
`50ab3770c` (`tt361n`) and this change (`tt362n`) using
one job, compact diagnostics, reference evaluation, default
limits and `OCAMLRUNPARAM=o=25`.

In the new termination group test, build a binary tree to depth
eleven before a recursive call. The successful case retired 23.3%
fewer instructions and used 4,538,368 fewer bytes of peak RSS.
The non-decreasing call following the argument was still rejected,
with 23.0% fewer instructions. The nested loop was also rejected,
with unchanged peak RSS. Agda 2.8.0 with double checking agreed on
all three. The 789 definitions of TypeTopology's `Bases` checked
with mean user time moving from 2.780 to 2.775 s and peak RSS from
183,681,024 to 175,128,576 bytes. All paired outputs matched.

The [previous monitor](../2026_12_22_solved_constructor_inputs/README.md)
stopped the computation experiments at 3,425,484,800 bytes during
termination checking. The release candidate checked all 50 definitions
in 24.45 s elapsed at 201,687,040 bytes peak RSS. The first run
included a stack sample. Agda 2.8.0 also accepted the pinned source.
Lint, 2,511 native cases and 30 module system HIR comparisons passed.
