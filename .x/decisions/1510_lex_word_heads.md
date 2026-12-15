# Reuse the first scalar of an Agda word

[The lexer](../../agda-oxide/syntax/lex/lex.ml) already knows what started
a word. In the ASCII fallback it has one word byte, as checked by
`Classes.last-branch-is-word` in [the model](../../agda-oxide/syntax/lex/lex.agda).
On the Unicode path it has decoded a valid scalar and excluded whitespace.
Start the run after that scalar and advance the column by one. Previously
the run tested the first byte again and decoded a leading Unicode scalar
a second time.

Compare the finished byte length with the first scalar's width. Equality
means that no subsequent scalar belongs to this word. Only then can we
classify punctuation, digits and Unicode delimiters directly. All other
single scalars are names. Keep the existing checks for longer spellings,
including `->`, `forall`, numbers, and reserved parts of mixfix names.
A malformed following byte stays at the start of the next token.

The [paired measurements](../bench/history/2026_12_15_lex_word_heads/README.md)
separate the effect of skipping the first scalar from direct classification.
Together they reduced median paired CPU time by 6.76% to 13.38% across
three groups, with equal managed allocation. Token storage and all limits
are unchanged. OxCaml checks `scan_word` for zero heap allocation on normal
returns and both single-scalar classifiers on all paths.

The [native cases](../../agda-oxide/syntax/lex/lex_test.ml) exercise all
four UTF-8 widths before a malformed byte, the same spellings extended by
a prime, and a 1 MiB Unicode name under the existing allocation ceiling.
The model covers progress and positions. Equality of native token kinds
and diagnostics is differential test evidence. The effect on a complete
type check remains unmeasured.
