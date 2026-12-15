# Apply the slot's quantity when checking a dot pattern

In `Scope.Split`, the clause beginning `splitAssoc (ConsL x p)` uses
`.x` at an erased argument of the second `ConsL`. The checker used the
slot's type with the surrounding clause's run-time mode. That rejected
an erased variable even though the constructor argument is erased.

Use the slot's quantity for the dot expression and its equality check.
The existing comparison still requires the expression to agree with the
value determined by the patterns. The clause body uses its own mode.
This follows Agda 2.8.0's dot check, which applies the domain's modality
before checking the expression and comparing the terms.

The reduced erased-index example checks in pinned Agda 2.8.0 with
`--double-check` and in all four Ag2O modes. Both reject a mismatched dot
and an erased variable returned at run time. A relevant field fixed by
an erased index is a separate coverage gap in forcing analysis. Agda
accepts that reduced control and the current checker reports
`VariableIsErased`.

Original `Scope.Split` and `Scope.Sub` agree across four Ag2O modes with
78 and 25 definitions, respectively. They pass normal pinned Agda with
their library settings. The direct Scope inventory reaches eight of 14
modules; the remaining six first stop at termination of `subToIn`.
The pattern and differential suites, format, lint, and line audit passed.

A same-output control checked 130 definitions in eight alternating
pairs on Darwin arm64. Median process CPU for that input was 28.15 ms
before and 28.34 ms after.
