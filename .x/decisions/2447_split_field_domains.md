# Reflecting checked constructor field domains

A macro can inspect the application in the type of a pattern variable.
For example, evaluating `suc k + n` can hide the addition head, and
evaluating a parameter can erase a reference to a named constant.

Reuse the checked constructor telescope built for positivity, retaining
one term per constructor with fields. Scope the clause problem to checking
the body and restore the outer problem on return or exception. Recover
the final split argument's written parameters and substitute the preceding
rigid fields in telescope order. Preserve named literal instances. Require
agreement with the inferred type before exposing the result to inferType.

Leave unsupported splits withheld, including ambiguous field order and
non-rigid preceding fields. More general indexed splits remain open.
The reflection, quotation, expression and unification suites passed
554 cases including the differential check.

See the [control measurements](../bench/history/2026_12_18_split_field_domains/README.md).
