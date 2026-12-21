# Retain completed calls in field types after a later split

The [ABBA controls](controls.tsv) compare the release at
`85e6ab2cd` (`tt316n`) and the change on top of `f2bd8e483`
(`tt318n`). The intervening commits record package coverage.
Both use reference evaluation with one job, default checker
limits, compact diagnostics and `OCAMLRUNPARAM=o=35`.

The depth-eleven family in the clause regression checks ten
definitions on each build. Retired instructions fell from
1,160,630,002 to 141,559,571 and maximum RSS fell from 41,746,432
to 17,743,872 bytes. The small positive case costs 0.005% more
instructions. The wrong index and unsolved argument retain identical
errors. Agda 2.8.0 with double checking agreed on all four outcomes.
PerfectMaps still checks 399 definitions. Mean user time rose from
1.42 to 1.43 s and peak RSS rose by 180,224 bytes.

With a test budget of 6,500 steps, the depth-eleven case exhausted
the baseline and passed with the change. A budget of 200 still
exhausts the checker. Release lint, 2,500 named cases and 30 module
system HIR comparisons passed.

## Groups.Large

With `OCAMLRUNPARAM=o=25`, the external RSS monitor stopped
the baseline after 47.66 s user time. Peak RSS reached 2,715,303,936
bytes before termination. The candidate checked 11
definitions in every evaluator at the original limits. Reference
evaluation took 25.40 s user time at 445,349,888 bytes peak RSS.
