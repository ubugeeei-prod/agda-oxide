# Honor the client's hover format preference

The [LSP hover capability](https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/#textDocument_hover)
lists content formats in preference order. A client advertising only
`plaintext` used to receive Markdown with visible Agda fences. Choose the
first supported format during initialization and store only that choice
in the session. Keep Markdown as the default when the list is absent,
empty, or contains only unknown strings. Reject a malformed list with
`-32602` and let the client retry initialization.

Render plain text directly from the resolved symbol. Removing punctuation
from the Markdown response would also remove backticks written by the
author. Both formats use the same cursor lookup, checker types, UTF-16
ranges, and bounded documentation query.

Four framed `ag2o lsp` sessions opened the same CRLF document and requested
a local name after a surrogate pair, a builtin constructor, a module, and
a literal. A plain-text-only client and a client preferring plain text
now receive identical plain text, including the backticks in the comment
“Two `suc` calls.” The default and Markdown-first streams remain byte-for-byte
identical to their previous output. All four sessions retain the same
ranges, null result on a comment, and error for a split surrogate pair.
