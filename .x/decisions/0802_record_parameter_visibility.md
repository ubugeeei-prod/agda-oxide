# Preserve instance parameters when hiding a record telescope

Agda 2.8.0 applies `hideOrKeepInstance` to the record context
in [Rules.Record](../fixtures/git/agda/src/full/Agda/TypeChecking/Rules/Record.hs)
and to constructor parameters through `hideAndRelParams`. Hide ordinary
parameters, including enclosing module parameters, while retaining
instance binders for search inside the module and at calls. Use the
same operation when closing a projection copy.

When a constructor is checked, match the visibility of a written
parameter before consuming it. An expected datatype already supplies
omitted parameters. Without that information, ask instance search
for omitted instance parameters. Constructor terms still omit the
parameters.

Pinned Agda accepted the reduced record body, projection, member,
written constructor argument, type-directed constructor and inferred
constructor with an instance. It rejected single braces for the member
and constructor, and rejected inference without an instance. The
[tests](../../agda-oxide/semantics/elab/datatypes/records_test.ml) cover both
outcomes. This change does not address parameter erasure in general.

A focused agda2hs run retained the 70 successes at 7753ec97 and added
Haskell.Law.Eq.Def (21 definitions). Nine other roots now stop at
Haskell.Law.Eq.Instances:64. All 216 selected upstream successes and
388 selected rejections passed. See the
[comparison](../bench/README.md#record-parameter-visibility).
