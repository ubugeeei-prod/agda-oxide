# Preserve scoped calls in rigid solutions

The release on `40f3a4e53` (`tt364n`) and the candidate on
`6be644c1a` (`uq370n`) ran with one job, default checker limits
and compact diagnostics. The intervening commit only adds evidence.

UniMath's `cartesian-products-set-quotients` previously exhausted
the step budget after 30.07 s elapsed and 29.79 s user CPU.
The candidate checked all 25 definitions in 8.39 s elapsed and
7.40 s user CPU. Maximum RSS went from 341,180,416 to 334,020,608
bytes. These reference runs used `OCAMLRUNPARAM=o=16` and reached
different outcomes. The same setting checked all 971 definitions
of Equality's `H-level/Truncation/Church` in 19.26 s user CPU.
Both files and TypeTopology's `C-Spaces.index` (o=25) passed
all four evaluators. These are existing ledger paths.

The [ABBA controls](controls.tsv) used reference and o=25.
Outputs matched. Mean user CPU changed from 1.755 to 1.760 s
on Substitution, 3.260 to 3.270 s on Function-universe and 2.785
to 2.765 s on Bases. Retired instructions changed by −0.15%,
+0.08% and −0.18%. Peak RSS fell by 0.13 MB on Substitution and
rose by 1.16 MB and 0.48 MB on the other two. Lint, 2,512 native
cases and 30 module system HIR comparisons passed.
