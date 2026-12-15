# Resolve proof selections before searching for proofs

The proof quick fix compared the client's raw columns with each solved
goal's UTF-16 positions. A cursor past the end of a line missed a goal at
the end, and a selection starting inside a surrogate pair could offer an edit.
The [LSP position rule](https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/#position)
clamps an oversized column to the line length.

Use the same document index as range formatting. Reject reversed ranges
before clamping. Resolve both endpoints to byte offsets once, before the
proof query, and compare them with each goal's token span. If both endpoints
clamp to the same offset, apply the cursor rule. Otherwise require overlap.
The existing proof and version checks still govern the returned edit.

A framed `ag2o lsp` session opened version 7 of a CRLF document containing
`id : (A : Set) → A → A` and `id A 😀 = ?`. At UTF-16 column 11 of the
second line the client received one fix. At column 99 it previously received
none. Replaying the same frames now gives the same versioned edit at both
columns and for the range from 11 to 99. It replaces columns 10 to 11 with
`😀`. A range from 6 to 11 splits the binder and now returns `-32602`.
The session test also checks that rejected ranges start no proof queries.
