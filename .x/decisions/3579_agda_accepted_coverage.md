# Aim for the pinned files that Agda accepts

The [corpus](1060_project_fixtures.md) set a target of 100% for each
inventory. That target cannot be met while accepting only what Agda 2.8.0
accepts. For example, Agda rejects the following files, and other files in
the same project depend on them:

| File | Files that depend on it | Reason |
| --- | ---: | --- |
| 1Lab `Prim/Type` | 762 | needs a fork's option and builtins |
| HoTT-Agda `core/lib/Funext` | 319 | unresolved instance |
| kitcat `Core/HLevel/Base` | 267 | termination |
| Licata's HoTT `lib/First` | 227 | illegal name `-2` |
| HoTT-Intro `book/W-types` | 66 | termination |

The project owner chose the files that Agda accepts as the goal. Keep the
rate over every file as well, so that a smaller denominator cannot pass for
progress. The [fixture guide](../fixtures/README.md#coverage-goal) states
when a file may be left out.

Agda's own primitive sources are not left out. Loading them a second time
beside the installed copies fails, which says nothing about their contents.

`cubical_categorical_logic` stays in the goal for now. Agda accepts the
`Presheaf/More` module that 236 other files depend on, but it needs the
[square endpoint](0705_square_endpoint_oracle.md) in Cubical v0.9 that
`--double-check` rejects. Ag2O keeps checking that endpoint. Should these
files count, or should the project move to a corrected Cubical?

The [classification](../bench/history/2026_12_22_agda_acceptance/README.md)
found 2,664 rejected files, 179 accepted and 65 undetermined.
