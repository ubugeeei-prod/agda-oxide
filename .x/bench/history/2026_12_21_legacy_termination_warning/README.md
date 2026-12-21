# Warn on the legacy termination pragma

The [source cases](cases.tsv) compare `c15d3820a` with the
helper and spelling changes. The obsolete form still fails
under safe mode and warning promotion. A wrong body, a hole,
missing coverage and an attempted reduction fail independently.
The isolated suites passed 259 cases. A mixed group with an
earlier pending signature remains a conservative rejection.

The [package controls](../2026_12_21_sealed_pattern_lambda/controls.tsv)
measure the same two releases. The combined build at `6d716f7ee`
with the local relation and callback changes checked all 93
definitions of CS410 2014 Ex4Sol with all four evaluators.
The obsolete pragma warning and two old builtin warnings are
present in every result. Agda 2.8.0 also accepted the file
with the obsolete pragma warning.
