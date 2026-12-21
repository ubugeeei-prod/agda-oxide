# Keep completed builders in record module applications

The [reference control](controls.tsv) checks 354 definitions of
Categories.Enriched.Category.Underlying with the same pinned
stdlib, one job and default checker limits. Both release builds
use `6778bec1d` (cc212n) with runtime `OCAMLRUNPARAM=o=15`.
Only en28 has the applied-module change. The first baseline was
paused under load. Its elapsed and instruction readings are
invalid and marked with dashes. Using the clean repeat, the
chronological BBAA means are 47.225 to 8.850 seconds user and
56.78 to 9.80 seconds elapsed. Peak RSS changed from
1,008,926,720 to 250,118,144 bytes.

In [small ABBA cases](examples.tsv), the section alias (enrec5)
now fits 6,500 steps and checks 19 definitions. The dependent
let-module case (enrec6) still exhausts that budget. Both use
`grow 12`. The smaller controls use `grow 3`. Both
builds reject the incorrect witnesses and the unresolved hole.
The independent applied-module suite passed 59 cases and one
module-system differential. Agda 2.8.0 and the checker also
agree on a nested level join and reject a swapped argument
and a missing witness there.

A combined build at `73142ed6f` with the two interval and
module changes passed lint, 2,435 native cases and 30 HIR
cases. On `b3777abb2` with this change, lint and 648 cases
covering expressions, applied modules and unification passed.
