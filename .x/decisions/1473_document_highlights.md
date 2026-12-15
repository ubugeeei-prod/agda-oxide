# 1473 Highlight resolved names in the current document

Advertise `documentHighlightProvider` and answer
`textDocument/documentHighlight` from the same document snapshot and
resolution index as hover. Identify matches by their declaration path,
module and byte span, together with the symbol's kind and qualified name.
A literal links to its type for navigation, so it does not select that
type's highlights. Local pattern binders whose site is present only on
their uses can still be selected and listed from the current snapshot.

Use the shared UTF-16 position readers and range writer. Return at most
4,096 ranges per request, with the existing resource error on overflow.
The index bounds the occurrence scan. Results include only this document
and reflect its most recent synchronized check.

Protocol tests cover initialization, ordered ranges, imported names,
shadowing, error positions, and results after a document edit. A framed
stdio probe confirmed the same behavior on an astral-character binder
and its uses, including clean shutdown.

[Language Server Protocol document highlights](https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/#textDocument_documentHighlight)

Framed requests returned 4,096 ranges at the limit and error `-32001` for
4,097 matching uses.
