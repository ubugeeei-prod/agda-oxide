# Recover hidden field indices after a split

The [change](../../../decisions/2903_refined_field_goals.md) lets the pinned Cubical Mini
`Order.Constructions.Ordinal` check the restricted field query at line
45. Checking now reaches the application at line 150. This contributes
no completed file. The release checker still accepts `Lex.Vec` (16
definitions) and `String` (77). The focused run passed 736 cases.

[Controls](controls.tsv) use the same pinned `Order.Constructions.Lex`
input, one job and reference mode. Both release builds checked 255
definitions in every run. A has the production sources at `614b1574c`
and B includes the field reconstruction. Median user time was 8.42 s
and 8.405 s respectively. Maximum peak RSS was 428900352 and 428818432
bytes. The timing difference is within the observed variation.
