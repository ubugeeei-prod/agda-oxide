# Keep tilde diagrams in Markdown prose

Revise the tilde restriction in [1059](1059_literate.md). Both
[Agda 2.8.0](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/Syntax/Parser/Literate.hs#L200-L231)
and [Mikan](https://codeberg.org/1lab/mikan/src/commit/2f7dce157928563a52632be23765ae28776c5afe/src/full/Mikan/Syntax/Parser/Literate.hs#L250-L351)
recognize backticks as Markdown code delimiters. A `~~~{.quiver}`
figure or a `~~~agda` line in prose leaves the scanner in prose. Do
not enter a foreign block, since that could hide a real Agda block on
the next line. Inside code, tildes still go to the ordinary scanner.

Keep rejecting a line that starts with tildes and ends with a triple
backtick opener. Agda sees the opener after the prefix, while Mikan
treats that line as prose. Keep the requirement for significant code.
Both upstream compilers accept a tilde-only document as empty prose.
Ag2O deliberately refuses to count it as checked source.

Both upstream compilers accepted a figure between code blocks and a
tilde-delimited example containing an unknown name in prose. Both
rejected a reference to a name declared only in the example, a missing
name in a real block between tilde lines, a missing name after a
figure, tilde lines inside code without valid declarations, and an
unterminated comment. All four Ag2O evaluation modes agreed on the
nine controls, including the two conservative rejections above. The
new regression failed before the fix. The 58 lexer cases and the
production I/O audit passed.

The [fixture and cost check](../bench/history/2026_12_16_markdown_tildes/README.md)
records the next 1Lab failures. Further progress depends on support
for the pinned Mikan dialect. Keep the package denominator and Agda
smoke suite unchanged.
