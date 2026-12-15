# Fold declaration blocks from the current document syntax

The LSP folding request uses the workspace's parsed document. It walks the
declaration blocks in source order, returning whole-line ranges for containers
with bodies. A following declaration caps the previous block. Token positions
and the document index give the line bounds across CRLF and multibyte source
text.
The parser keeps the file's module header separate from its declarations.
Folding starts at declarations inside that header, including nested modules.

Return up to 1,024 ranges, or the client's smaller advertised limit. When
several blocks start on one line, the outer block takes that line's fold.
Protocol tests cover nested declarations, sibling boundaries, the client
limit, and edits that break and restore parsing. Folds also work for parsed
documents with type errors. [LSP folding ranges](https://github.com/microsoft/language-server-protocol/blob/gh-pages/_specifications/lsp/3.17/language/foldingRange.md)
