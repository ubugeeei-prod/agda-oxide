# Record pragmas under fatal warnings

[Decision 2121](../../../decisions/2121_record_pragmas.md)

## Package checks

Use the manifest source root with `check --diagnostics compact --jobs 1`,
the original package options and separate reference, cached, native and
projection runs. Each mode checked the same definition count. Agda 2.8.0
with `--no-default-libraries --double-check` also accepted each original.

| Package | File under src | Definitions |
| --- | --- | ---: |
| Cubical Mini | Foundations/Notation/Brackets.agda | 6 |
| Cubical Mini | Foundations/Notation/Decidability.agda | 12 |
| Kitcat | Core/Type.lagda.md | 31 |

Four positive and five negative projection displays agreed with Agda
in all modes. Nine isolated constructor cases matched across the four
modes with unrelated record directive warnings disabled in Ag2O.
An additional nested eta wrapper produced a fatal InlineNoExactSplit
in Agda and a refusal in Ag2O. Native checking passed 92 pragma cases,
one primitive differential and nine warning trigger cases.

## Controls

OxCaml 5.4.0+ox on the same machine. In the ABBA reference runs, A is
the projection display change on 69349d47, B includes the constructor
change and intervening updates to universe-variable checking and the
prelude test. Every run of UF/TruncationLevels.lagda checked 32
definitions. Every run of Brackets.agda checked six. This measures the
combined changes. No speed improvement is claimed at this time scale.

| Source | Build | Wall (s) | User (s) | Peak RSS (bytes) | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| TruncationLevels | A | 0.12 | 0.11 | 33931264 | 1000950780 |
| TruncationLevels | B | 0.12 | 0.11 | 34193408 | 1000516563 |
| TruncationLevels | B | 0.12 | 0.11 | 34308096 | 1000387966 |
| TruncationLevels | A | 0.12 | 0.12 | 34209792 | 1001908180 |
| Brackets | A | 0.01 | 0.00 | 11272192 | 48131197 |
| Brackets | B | 0.00 | 0.00 | 11173888 | 46596176 |
| Brackets | B | 0.00 | 0.00 | 11173888 | 46676368 |
| Brackets | A | 0.00 | 0.00 | 11272192 | 48373357 |
