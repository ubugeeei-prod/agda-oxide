# Read a final TeX code region through EOF

TypeTopology opens a final `\begin{code}` without `\end{code}` in
`Integers/Order.lagda` at line 798, `UF/SetTrunc.lagda` at line 18 and
`deprecated/Categories/Functor.lagda` at line 3. The pinned
[Agda TeX processor](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/Syntax/Parser/Literate.hs#L172-L197)
reads the remaining lines as code. This updates the TeX restriction in
[1059](1059_literate.md) and [1091](1091_markdown_end_of_file.md).

Use the same EOF rule for Markdown and both TeX suffixes. Run the
ordinary scanner to the original byte limit and retain all diagnostics.
Continue to reject documents with no significant code and unclosed
foreign fences.

Agda 2.8.0 with `--safe --double-check` and Ag2O both accepted a
definition in the final block of a two-block document without a final
newline, for both `.lagda` and `.lagda.tex`. Both rejected a wrong sort
at line 8 column 5, an unterminated comment and an unmatched parenthesis.

Two temporary TeX mutations compiled separately. Restoring the closing
marker requirement rejected the valid declaration. Consuming the last
region as prose yielded zero declarations instead of one. Both mutations
failed the lexer and checker cases. After restoration all 37 lexer and
63 checker cases passed.

The `final-code-lossless` lemma proves that skipping the earlier token
spellings and concatenating the final region's spellings recovers every
remaining byte in the scanner model. It assumes the prefix lengths are
given. Delimiter classification and the native implementation remain
outside the theorem. Agda double checking and all four Ag2O evaluation
modes passed on `lex.agda`.
