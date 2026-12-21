# Compare retained calls exposed by a solution

The [ABBA controls](controls.tsv) use release builds at
`1ab34581f` (`tv282b`) and with this change (`tv282n`).
All invocations used reference evaluation, one job,
compact diagnostics, default limits and `OCAMLRUNPARAM=o=35`.

The positive input has 500 proofs by transitivity and symmetry
of `pick false 0 b ≡ true` given the reverse equality. The
three-argument function `pick` returns its last argument for
literals 0 through 17 and in the fallback clause. Both builds
checked 504 definitions. Mean retired instructions fell from
436.4 to 417.3 million and peak RSS from 29,966,336 to
29,769,728 bytes. With a final false claim by reflexivity
the diagnostics were identical at 1033:9. Instructions fell
from 438.0 to 419.3 million and peak RSS from 29,999,104 to
29,802,496 bytes. Both controls took 0.04 s elapsed and
0.03 s user time on each build. Agda 2.8.0 with double
checking accepted the first and rejected the second.

TypeTopology's PerfectMaps checked 399 definitions. Mean user
time went from 1.430 to 1.425 s and peak RSS from 126,615,552
to 126,550,016 bytes. The new regression exceeded its work
bound on the base build. Both releases exhausted the default
step budget on FailureOfTotalSeparatedness, which remains
outside the cumulative count.

The candidate passed the lint alias, 1,571 named cases
and 30 module system HIR comparisons.
