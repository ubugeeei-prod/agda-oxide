# Distinguish typed pattern names from attributes

The parser records the name and parenthesized pattern separately in a
typed binder such as `{a@(box n) b@(box m) : Box}`. Use those boundaries
to identify the separator, as for an explicit clause argument. Keep
nested at-signs and unrelated attributes visible to the warning checks.

Agda 2.8.0 with `--double-check` and the release checker accept the
two-binder example with `-Werror`. All 13 warning trigger cases passed,
including the nested refusal. Checking Cubical Mini's
`Functions/Fibration.agda` now reaches the type of the interval
application at line 31. It remains outside the coverage count.

The control used 0.0675 seconds more mean user CPU and 114,688 more
bytes at peak with other verification running concurrently.

See the [control measurements](../bench/history/2026_12_19_typed_pattern_at_signs/README.md).
