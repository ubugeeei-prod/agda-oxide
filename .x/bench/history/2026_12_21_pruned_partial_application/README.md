# Recover a partial application after pruning

The [ABBA controls](controls.tsv) compare `tp264base` at
`a24eebb77` with `tp265n` including this change. Both releases
used reference evaluation, one job, compact diagnostics,
default limits and `OCAMLRUNPARAM=o=35`.

Eighty copies of the equality in the expression test with
`{f = λ _ → f section}` supplied to `left` checked 89 definitions.
Both builds averaged 0.02 s elapsed and 0.01 s user time.
Peak RSS went from 25,985,024 to 26,001,408 bytes. Appending
the false case produced identical diagnostics at 189:39 and
the same times, with peak RSS of 26,066,944 bytes in both.
TypeTopology's PerfectMaps checked 399 definitions, with
mean user time of 1.430 to 1.415 s and peak RSS of
126,877,696 to 127,729,664 bytes.

Appending the implicit case instead changed an unsolved
argument at 189:39 to 90 checked definitions. Agda 2.8.0
with double checking agreed on all three controls.
The new rename and elaboration tests failed on the base.
The candidate passed the lint alias, 2,474 named cases and
30 module system HIR comparisons.

On the pinned TypeTopology source, a reference run with
`OCAMLRUNPARAM=o=25` passed the original failure at
`Ordinals/FailureOfTotalSeparatedness.lagda` line 363.
A diagnostic build reached the local proof in
`τ-⊥-no-preds` before exhausting the step limit.
No path is added to the inventory here.

With `cef0b3f85` integrated, the lint alias and 842 named cases
passed. The three positive source variants checked and the
wrong endpoint still failed.
