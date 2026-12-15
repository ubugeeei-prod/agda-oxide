# Link import declarations to the modules the checker resolved

Answer the [LSP document link request](https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/#textDocument_documentLink)
with the target URI already present. Walk parsed declarations in source
order. For each import, require a module occurrence at exactly the imported
name's byte span with a source site in the current navigation index.
The dependency set includes missing candidates and transitive imports.
Module occurrences alone also include headers, aliases and ordinary uses.
Neither set on its own describes the links an editor should offer.

Reuse the UTF-16 position index and the same URI lookup as go to definition.
An open import keeps its client URI. Closed files use encoded paths, and
embedded modules use their read-only virtual documents. Borrow the lookup
for this request. No additional file read, resolution pass or retained link
cache is needed. The first import can force the check's cached navigation
index. Missing resolutions produce no link. A truncated index that cannot
supply an exact match signals exhaustion.

Limit a request to 262,144 declaration visits, 1,024 import lookups
including unresolved names, and 1 MiB of URI text. Tests check the last
accepted lookup and byte budgets and reject excess work without a partial
reply. An instrumented file reader verifies that link queries perform no
reads across disk, open overlay and closed overlay states.

A framed `ag2o lsp` session returned `-32601` even though definition found
both modules. Replaying the same CRLF input now links `𝔸` at UTF-16 columns
21 through 23 after an emoji and links `Agda.Builtin.Nat` to its builtin URI.
A late cancellation leaves the next request intact. Changing the import to
a missing module or closing its only source removes the link. Repairing the
edit or reopening restores it. An edit splitting a surrogate pair invalidates
the document and the next request returns `-32602`. The serial session still
does not interrupt a request in flight.
