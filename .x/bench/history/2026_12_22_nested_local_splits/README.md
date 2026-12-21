# Wait for the enclosing use before a nested local split

Agda 2.8.0 with double checking accepted a local alias with
two unknown domains, a nested pair split and a computation
proof. The release at `a54da128b` rejected the split. The
candidate at that commit and the combined build on `5d357be96`
both passed all five outcomes in each evaluator. Wrong results,
missing branches, nondecreasing recursion and holes still fail.
The combined build passed lint, 2,514 named cases and all 30
module system HIR comparisons.

The [ABBA controls](controls.tsv) isolate this change on
`a54da128b` (`uq370n` to `tt371n`). Both release builds
ran reference with compact diagnostics, default limits,
one job and `OCAMLRUNPARAM=o=25`. Outputs matched. Mean
user CPU changed from 1.785 to 1.745 s for Substitution,
3.265 to 3.270 s for Function-universe and 2.785 to 2.765 s
for Bases. Retired instructions changed by −0.18%, −0.08%
and +0.02% respectively. Peak RSS rose by 0.36 MB for
Function-universe and fell by less than 0.32 MB on the others.

TypeTopology's `LatticeOfCompactOpens-Duality` stopped at
the nested pair on line 417 before the change. Both candidates
exhausted the checking budget instead. No new coverage is
claimed for this source.
