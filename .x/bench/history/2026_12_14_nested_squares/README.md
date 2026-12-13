# Squares inside constructor fields

The [inventory](checked.txt) adds four original Cubical f92da774
modules to the [previous 778](../2026_12_14_groupoid_quotients/checked.txt),
reaching 782 of 1,257 (62.21%). The inverse map in Maybe splits a
quotient inside `just`. [Decision 1204](../../../decisions/1204_nested_square.md)
explains the extra case and the boundary checks.

| Module under Cubical | Definitions |
| --- | ---: |
| Structures.Relational.Maybe | 31 |
| Structures.Relational.Macro | 30 |
| Structures.Relational.Auto | 35 |
| Relation.ZigZag.Applications.MultiSet | 109 |

Agda 2.8.0 accepted all four modules with the package flags. For
each original source run `ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include ROOT FILE`.
The reference, cached, native and projection modes produced identical
outputs at the default limits. The integrated CLI SHA-256 was
`2575ad72d020578b925ab72261948aac15f5d1bcfa6429a9edcf7d39b814ed8d`.
The next importer, Papers.RepresentationIndependence, exhausted the
default checking budget and is excluded.
