# Read a final Markdown code block through EOF

[Kitcat](1087_library_inputs.md) opens an Agda block at line 7 of
`Core/Type.lagda.md` and leaves it open through the last declaration.
The pinned [Agda Markdown processor](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/Syntax/Parser/Literate.hs#L198-L231)
uses `caseLine []` to end its code loop at EOF. Follow that rule for
labelled and unlabelled Agda blocks. This revises the closing delimiter
requirement in [1059](1059_literate.md) for Markdown code only.

Use the ordinary token loop on the entire remaining region. There is no
synthetic delimiter or extra source buffer. The same token and nesting
limits apply. Keep rejecting documents without significant code, unclosed
foreign blocks and unclosed TeX environments.

Agda 2.8.0 with `--safe --double-check` and agx both checked a declaration
in a second block ending without a newline. Both rejected a wrong sort at
line 8 column 5, an unclosed block comment and an unmatched parenthesis.
The lexer suite passed 37 cases and the checker suites passed 63.

Upstream accepted `Core.Type` with Kitcat's library flags. With that same
library configuration, agx moved from a lexical error at line 7 to the
unsupported `MisplacedAttributes` warning under `-Werror` at line 67
column 13. `Core.Base` also reached that warning at line 44 column 11.
These files remain outside the accepted count.
