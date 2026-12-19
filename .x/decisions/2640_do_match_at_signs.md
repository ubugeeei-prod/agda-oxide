# Recognize named patterns before a do bind arrow

A parsed `Do_match` distinguishes its pattern from the monadic action
and fallback clauses. Reuse the explicit clause argument rule to mark
the separator in `x@(suc a) ← n`. Keep nested at-signs and those in
the action visible to fatal warning checks.

The release warning suites passed. With `-Werror` Agda 2.8.0 under
`--double-check` and the release checker accept a successor match with
a zero fallback. Cubical Mini's `Meta/Reflection/Base.agda` advances
from the bind at line 126 to an extended lambda at line 240. Neither
the module nor its dependents are counted here.

The substitution control used 0.0025 more mean user seconds. Both
controls used 98304 more bytes at peak.

See the [control measurements](../bench/history/2026_12_19_do_match_at_signs/README.md).
