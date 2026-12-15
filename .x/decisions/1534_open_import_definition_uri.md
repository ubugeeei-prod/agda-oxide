# Preserve the editor's URI for definitions in open imports

The loader looks up an open import by its normalized path. The editor
identifies that document by the URI sent with `didOpen`. Re-encoding the
path for a definition could pair an unsaved position with a second URI
that the server did not recognize as open.

Look up the target path in the existing open-file map when answering a
definition. Pass that lookup to navigation for this request only. Closing
the document removes the entry, so the next request uses the encoded disk
URI again. The checker snapshot still determines the range. Local names and
embedded modules keep their existing URI rules.

A framed `ag2o lsp` session navigated from `Main.agda` to a declaration on
line 1 of `Lib.agda`. Opening `file://localhost/…/%4Cib.agda` moved the
declaration to line 3 in the unsaved text. The old reply used line 3 with
the disk URI, which failed a follow-up hover with `-32602`. The same input
now returns the exact open URI, where hover shows the unsaved comment.
After close the result returns to line 1 and the disk URI. The other 11
responses were unchanged.
