# Retain literate prose as lexical trivia

Use the line rules in the pinned Agda
[Literate.hs](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/Syntax/Parser/Literate.hs)
for Markdown and TeX. Keep the extension list beside the scanner so
callers can use the same suffixes for direct input and imports.

Markdown accepts an unlabelled or lower-case `agda` triple-backtick
opener at the end of a line. A standalone triple-backtick line closes
the block. Other language fences with an ASCII alphanumeric or hyphen
tag exclude all their contents, including apparent Agda openers.
TeX uses the same rules for `.lagda` and `.lagda.tex`. An unescaped
percent ends the search for a begin marker. A closing marker may be
indented with spaces and tabs. Text following either marker is prose.

Scan whole code regions against the original source and emit prose and
delimiters as block comment trivia. Split the final newline into a
newline token so formatting can recognize it. This preserves byte ranges,
source spelling, physical lines and indentation, including across blocks.
Each line is classified once. Each byte then passes through the ordinary
scanner or the prose cursor. No layer list or second source buffer is
retained. The original byte, token, nesting and diagnostic limits apply.

Refuse absent or comment-only code, unclosed blocks, tokens spanning a
closing delimiter and unsupported literate extensions. Reject unsupported
fence spellings such as tilde fences, uncommon line separators and
vertical tabs. The supported line endings are LF, CRLF and CR. This is a
conservative subset. Additional literate formats and spelling variants
remain open.

The native lexer suite passed all 36 cases, including exact green-tree
reconstruction, lexical positions, invalid UTF-8 and resource limits.
With the integrated checker, the pinned TeX fixtures `Literate`, `Issue97`,
`Issue97b` and `TeXQuotedDelim` checked, as did Markdown fixtures
`MdDontHighlightCode`, `MdHighlightCode`, `MdHighlightCodeAuto`,
`MdMultiLanguage` and `MdQuotedDelim`. The negative `MdSpanningComment`
was rejected. Two upstream successes deliberately receive a diagnostic
here. `Issue2355` comments out the entire block with percent signs and
`MdOneLine` has no complete block. Neither supplies a code region to check.

Outside a code environment TeX only looks for an opener. The second
closing marker at UF.Base line 904 in TypeTopology is therefore prose.
The positive test includes this sequence. An unclosed opening marker
still fails even if a closing marker occurred in earlier prose.
