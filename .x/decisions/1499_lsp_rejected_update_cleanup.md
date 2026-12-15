# Clear LSP document state when an edit is rejected

A newer edit with an invalid UTF-16 position discards the synchronized
document and asks the client to reopen it. The old diagnostics stayed visible
because there was no empty diagnostic publication. The session also retained
semantic token classes for that URI, so reopening an unparseable revision
could show classifications from the discarded document.

Use the same diagnostic publication as an explicit close. Publish an empty
list for the invalidated URI and refresh its import dependents. The session
forgets semantic token classes while reporting the rejected update. Older
versions leave the open document and its diagnostics alone.
[LSP diagnostic replacement](https://raw.githubusercontent.com/microsoft/language-server-protocol/gh-pages/_specifications/lsp/3.17/language/publishDiagnostics.md)

The regression starts with a document that publishes diagnostics and
semantic tokens. A stale edit leaves it open, a rejected newer edit clears
its diagnostics, and tokens for the reopened bytes match a fresh session.
The import test also checks the diagnostic refresh for the dependent file.
