# Lossless syntax dumps

This human-readable dump serves inspection and snapshot review. Tools read the
lossless tree through the typed syntax APIs. The renderer may change alongside
those representations.

`Lossless_dump.render` records the lexer-owned red/green tree and the parser's
concrete structure. The token tree follows source order. The concrete section
preserves parser child order. Both use half-open byte ranges. Declaration anchors
point to the token the current parser records.
Expressions expose their whole token intervals. Bindings and other concrete
records without source ranges use indented roles and references to their
constituent tokens.

The header is `agx-ir lossless v1`. The tree section records every token, with
its tree kind, lexer kind, and quoted original bytes. Byte escapes preserve
malformed input, line endings, and trivia. The concrete section records
expression forms, declaration forms, clause patterns, and syntax templates.
Lexical recovery rows carry stable error kinds and byte ranges.

`render_tokens` takes a lexed source and ends with `concrete unavailable`.
Both entry points return a complete in-memory string or raise
`Resource_exhausted` when the output or nesting budget is exhausted.

The Agda models cover one part each. [`dump_rows.agda`](dump_rows.agda) proves
that quoted bytes read back exactly and that output is charged to the budget.
[`token_dump.agda`](token_dump.agda) proves that the tree section's leaf rows
read back as the source for every lexer partition and quote-free labelling.
[`concrete_dump.agda`](concrete_dump.agda) proves that merging a record's fields
with its module assignments keeps both.
[`lossless_dump.agda`](lossless_dump.agda) proves that a dump that fits a budget
fits every larger one.
[`lossless_corpus_test.ml`](../../../.x/fixtures/lossless_corpus_test.ml) checks
the same round trip on every pinned corpus file and malformed variants. [Snapshots and native tests](lossless_dump_test.ml) check
the rendered layout, recovery, and limits.
