# Separate token storage, Agda scanning and markup

Keep the [lexer](../../agda-oxide/syntax/lex/README.md) interface unchanged.
Its implementation, tests and proofs previously occupied 1,710, 1,287 and
1,972 lines respectively. Split each by responsibility so that each file
stays within 666 physical lines.

- `Tokens` owns the shared boundaries, growth limits, positions, diagnostics
  and the [significant-token visitor](1581_cursor_trivia.md).
- `Agda_scan` classifies and consumes ordinary Agda input. Keep the loop
  over ordinary tokens with the scanner to avoid a call across modules
  for each token.
- `Markup_scan` selects the mode-specific scanner and handles transitions.
- `Lex` retains literal decoding, literate source traversal and the public
  operations. Keep the explicit zero-allocation forwarding function for
  `natural` so that the compiler checks the contract at the public boundary.

The new implementation modules are private to the wrapped library. Each
has a corresponding test suite and safe Agda module. Install the four
specifications together and re-export the original definitions through
`lex.agda` with explicit import lists. The Agda modules describe the
model. Native tests and differential comparisons exercise the executable.

All 57 original case names and 643 test string literals survived the move.
Upstream Agda 2.8.0 double-checked the four modules. The local checker
accepted the same 477 declarations in reference, cached, native and
projection modes. The [paired measurements](../bench/history/2026_12_15_lex_modules/README.md)
show unchanged allocation, including on malformed inputs and the
token limit. The earlier cursor improvement persists. Small changes in
combined scan and parse time vary by input.
