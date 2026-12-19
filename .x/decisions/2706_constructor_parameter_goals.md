# 2706. Restricted reduction in a constructor field

A macro filling the first field of a wrapper can ask for the written
type of the field under a list of excluded functions. When the field
is a direct parameter, the enclosing signature supplies that syntax.

Use the same context check as a direct goal. Require an unsplit clause,
the same constructor family and a parameter identical to the expected
field domain. Recheck conversion before reflecting the written term.
Retain the generated-clause fallback outside this case.

Agda 2.8.0 and the checker distinguish a named result family under
a function binder from its definitionally equal expansion. See the
[control](../bench/history/2026_12_19_constructor_parameter_goals/README.md).
