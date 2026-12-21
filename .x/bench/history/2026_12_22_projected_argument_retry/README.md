# Retry a projected argument when the record becomes known

The [ABBA controls](controls.tsv) compare the release at
`fab799939` (`tt318n`) and the change on `61d1f4e0a` (`tt327n`).
The intervening commits record coverage. Both runs used reference
evaluation with one job, compact diagnostics, default limits and
`OCAMLRUNPARAM=o=35`.

The four small controls kept identical diagnostics. A supplied pair
checked, a conflicting field failed and both incomplete inputs still
reported an unsolved metavariable. Agda 2.8.0 with `--double-check`
agrees on acceptance. Maximum RSS rose by 49,152 bytes per control.
For `Locales.PerfectMaps` both builds checked 399 definitions. Mean user
time rose from 1.43 to 1.44 s, mean retired instructions fell by
0.09% and maximum RSS fell from 126,156,800 to 125,698,048 bytes.

## Brouwer codes

A diagnostic build on `61d1f4e0a` stopped at line 351 of
`Ordinals.BrouwerCodesInterpretations`. The candidate checked 506
definitions under all four evaluators with `OCAMLRUNPARAM=o=25`.
Reference took 25.12 s user time and 472,907,776 bytes peak RSS.
This changed outcome is separate from the equal-output controls.
Release lint, 2,501 named cases and 30 module system HIR comparisons
passed.
