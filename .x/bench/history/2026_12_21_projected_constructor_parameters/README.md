# Infer earlier constructor parameters under a first projection

In Graded Type Theory at `fbe73619ae02`, the strength hidden by
`Σ_,_▷_▹_` is inferred after matching the equality proof. At
`0dc2d57f7` the checker stopped at `EqRelInstance.agda` line 166
on that match. Agda 2.8.0 checked the original file with the package
manifests in 54.93 s elapsed. The release build with this change
on `08baad8a2` checked 2,722 definitions in reference mode using
one job, default checker limits, compact diagnostics and
`OCAMLRUNPARAM=o=35`. It used 82.54 s user and 3,836,018,688 bytes
peak RSS. The package ledger requires all four evaluators separately.

The four evaluators agree with Agda 2.8.0 using double checking
on 16 small examples. Six check, including parameters with no
arguments, a preceding argument and a nested constructor. Ten fail,
including an unsolved strength, a wrong constructor and a dependency
on the pair. The latter can report an unsolved argument instead of
Agda's dependency error. The adjacent specification proves the
first projection equation for a parameter from an earlier context.
Lint and 2,061 native cases passed, including 105 index cases.

The [reference controls](controls.tsv) compare `08baad8a2` (be194)
with this change (er195n) in ABBA order. Repeat the test's `use`
512 times with explicit `box zero` and a fixed zero target. Both
builds check 1,030 definitions. Mean user time rose from 0.020 to
0.030 s, with the same 27,918,336 byte peak RSS. Append the example
whose hole can capture the pair. Both builds reject it at the same
position. Mean user time changed from 0.030 to 0.025 s and peak RSS
from 27,934,720 to 27,951,104 bytes. The times are close to the
timer resolution. Mean retired instructions rose by less than 0.2%
on each control.
