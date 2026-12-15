# Expand editor selections through concrete syntax

Support the [LSP selection range request](https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/#textDocument_selectionRange)
from the open revision's position index, tokens and parse tree. Expanding a
selection needs source spans even when type checking fails. If parsing fails,
return the current token and document ranges. Whitespace and EOF start with
the cursor itself. Never reuse spans from an earlier revision.

Sort references to the cursors by byte offset and build each chain from the
document inward, retaining the original order and duplicates in the reply.
Use folding's sibling and trivia boundaries for declarations and the parser's
token intervals for expressions. Descend into matching subtrees only. Keep
strictly nested ranges, so a one-token expression adds no duplicate step.
Forms without a finer traversal still contribute their outer span.

Share 262,144 syntax visits across a request. Limit both cursor count and
chain depth to 64. A trial with 128 cursors at depth 64 exceeded the JSON
node budget. At 64 by 64 the largest reply round-trips through the existing
encoder and parser. Tests exercise the last accepted visit and the next
one, excessive depth, excessive cursor count and lexical exhaustion.

A framed `ag2o lsp` session previously returned `-32601`. With CRLF input
and `𝔸 = suc (suc zero)`, the same request selects `zero`, `suc zero`,
`(suc zero)`, the outer application, the clause and the file. Removing the
closing parenthesis leaves the token and file. Restoring it restores all
six ranges. A position splitting the UTF-16 surrogate pair gives `-32602`.
