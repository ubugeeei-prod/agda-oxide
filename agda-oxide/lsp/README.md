# Language server

Run `ag2o lsp [--include DIR]... [--no-libraries]` with a client's standard input/output
transport. The serial session implements initialization, shutdown, incremental
document synchronization, versioned check/lint diagnostics, document and range
formatting, flat document symbols, folding and selection ranges, hover, go to
definition, import links, document highlights, semantic tokens, and checked
proof actions for clients supporting versioned document edits. Every feature
reads the shared document queries. UTF-16 ranges come from the owned text index.
Protocol output contains framed JSON only. Interactive proof development uses
the [`ag2o/` extension](interaction_protocol.md): goals, the infoview, Agda's interaction
commands, and the Unicode input table.

| Module | Responsibility |
| --- | --- |
| `wire` | Request fields, protocol values, diagnostic objects, and bounded message text |
| `sync` | Document updates, watched file batches, and published diagnostics |
| `document_imports` | Local file URI decoding, import lookup, and bounded dependency tracking |
| `outline` | Flat document symbols, import ranges, line folds, and syntax selections |
| `navigate` | Hover, go to definition, import targets, document highlights, and read-only builtin documents |
| `highlight` | Semantic tokens from lexing and the checker's resolutions |
| `edits` | Formatting edits and checked proof actions |
| `schedule` | Messages read ahead: coalesced document changes and cancelled requests |
| `interaction` | The `ag2o/` goals, infoview, and check notifications |
| `lsp` | The session's phases, dispatch, and the serving loop |

The client can send a full snapshot or UTF-16 range changes. Each change in
a notification addresses the text produced by the previous one. The server
checks and publishes the final snapshot once. Columns past the line end
clamp to that end. Invalid lines, reversed ranges, and positions splitting a
surrogate pair are rejected. Range work shares a per-notification budget.
Stale versions are ignored. A rejected newer update invalidates the document's
synchronized state. Reopen it before requesting analysis. Closing or invalidating
a document clears its diagnostics and cached semantic token classes.
Document versions use signed LSP integers.

Range formatting returns complete formatter edits contained in the UTF-16
selection. A nonempty selection reaching the end of the document can include
the final-newline insertion. Empty selections return no edits. Invalid lines,
reversed ranges, and positions splitting a surrogate pair are rejected.

A failed check continues past its error for the editor: the server blanks
the failed declaration, a single clause or a declaration inside a block
when it can, and checks again, reporting every error it
finds, sorted by position, with the first exactly as before, and resolving
the names after it. A declaration that only fails because it uses a failed
one is blanked without a diagnostic of its own. See
[error recovery](../../.x/decisions/1349_editor_error_recovery.md). `ag2o
check` still stops at the first error.

For local file URIs, the server applies the `.agda-lib` file that owns each
module exactly as `ag2o check` does, through the shared
[`Owning_library`](../semantics/check/owning_library.mli): the library's
`flags:` apply before the module's own `OPTIONS` pragmas, to the document and
to each import by its own owning library, and the `include:` directories of
the document's library and of the libraries its `depend:` names come first in
the search. `--no-libraries` turns this off, as for `ag2o check`. Diagnostics,
goals, the infoview, interaction commands, proof search and fills all use the
same library. The server then searches the checked module's root, the library
include directories, each `--include` directory in order, and the embedded
builtins. An open document
supplies its current in-memory contents when its path matches a candidate.
Disk reads happen at the executable boundary. The server records paths tried
during a check, including missing candidates and transitive imports. Opening
or closing a matching document, or changing its contents, refreshes affected
diagnostics for their existing document versions. Byte-identical changes reuse
the previous check. Clients must open an import to synchronize unsaved edits.

When the client supports dynamic registration, the server requests
watchers for the Agda source suffixes and `**/*.agda-lib` after
initialization. A created, changed or deleted library file re-checks every
open local document, since it can change any module's flags and include
directories. The host sends
`workspace/didChangeWatchedFiles` for creates, changes, and deletes.
The server deduplicates local paths and republishes affected open documents
once per batch at their existing versions. It ignores disk notifications for
open overlays and can retry imports that were previously missing. Hosts can
also forward notifications for include directories they watch.

`Lsp.handle` and `Lsp.receive` take one protocol message with a scoped file
reader. The native CLI starts the stdio loop through its typed `Serve_lsp`
effect and provides the filesystem reader and framing at the executable
boundary. A message-driven host can supply another reader and transport.

A request whose `params` is `null`, as vscode-jsonrpc sends for `shutdown`
and other requests without parameters, is read as one without `params`.

Frames, JSON, document storage, semantic work, result count, diagnostic text,
and response output have explicit limits. Invalid JSON can recover at the next
frame; malformed framing cannot. Unsupported requests return method errors.

`textDocument/foldingRange` reads the current syntax and returns whole-line
ranges for multiline nested modules, data and record bodies, declaration
blocks, and clauses with a `where` block. The server observes the client's range
limit up to 1,024 ranges and can answer on a parsed document with type errors.

`textDocument/selectionRange` expands each cursor from its token through
enclosing expressions and declarations to the whole document. Whitespace
and the end of the document start with an empty range. When an edit breaks
parsing, the server uses the current tokens and document without reusing
old syntax. Results preserve input order, including repeated positions.
The server accepts up to 64 positions, returns at most 64 ranges per
position, and shares 262,144 syntax visits across the request. Exceeding
any limit returns a resource error.

Hover and go to definition read the
[navigation index](../semantics/navigation/README.md) of the document's current
check: the one with its imports for a local file the host reads, otherwise
the standalone check. A position names the innermost resolved occurrence at
it, or the one the cursor follows. Hover uses the first supported format in
`textDocument.hover.contentFormat` (`plaintext` or `markdown`), defaulting to
Markdown when neither is listed. It shows the type the checker prints,
the kind, the qualified name, the defining module, `BUILTIN`
bindings, and the comment before the declaration. A variable shows its type
in the context of the use. Definition answers the declaration's location: in
the document, in another local file by its `file://` URI, or in an embedded
builtin module by its `agx-builtin:/Agda.Builtin.Nat.agda` URI. Names that
`Agda.Primitive` provides have no source and no location. The capabilities
advertise the scheme under `experimental.virtualDocuments`; the
`agx/virtualDocument` request with `{ "uri": … }` returns `{ uri, languageId,
text }` for a builtin module. For an open import, definition returns the
exact URI the client used to open it. Once closed, the file gets a URI
encoded from its path. Ranges in another file come from the snapshot the
checker read, or from the open document when its bytes are the same.
A document that does not parse has no occurrences, and the replies are
`null`.

`textDocument/documentLink` links the module name in each `import` and
`open import` declaration that the current check resolved to a source.
Targets follow the same URI rules as definitions. The reply includes the
target immediately, without a second request or another file read. A plain
`open`, an alias and a qualified use add no links. Unparsed documents have
no links. Each request can visit 262,144 declarations, look up 1,024 imports
and return 1 MiB of target URIs. Exceeding a limit returns a resource error.

`textDocument/documentHighlight` uses the same cursor and snapshot as hover.
It returns the current document's UTF-16 ranges in source order for the
selected declaration and its resolved uses. For imported symbols it returns
the uses in the requesting document. A pattern binder can be selected through
the declaration site recorded on its uses. Positions without a resolved name
and names without a declaration site return `null`. A reply exceeding 4,096
ranges returns a request resource error.

`textDocument/semanticTokens/full` classifies every token of the document.
Keywords, symbols, comments, pragmas, holes, strings, and numbers come from
lexing, so an unparsed document still gets them. A name takes the kind its
resolution in the current check has: `namespace`, `type` for a datatype,
`struct` for a record, `enumMember` for a constructor or pattern synonym,
`function`, `property` for a field, `variable`, `postulate`, `primitive`,
`sort`, or `macro`, with the `declaration` modifier at its own declaration
and `defaultLibrary` when an embedded builtin module or the kernel declares
it. A check that stops at an error resolves nothing after it, so past the
last resolved byte two sources keep the document colored. The classes of the
document's previous semantic tokens survive where its bytes survive, in the
common prefix and suffix of the two revisions, shifted in the suffix. A name
that is still unclassified takes the role its spelling has elsewhere in the
document when that is one role of a definition; a variable's spelling lends
none. Closing the document forgets its classes. Classification reads the
recorded resolutions without printing any type.

`textDocument/semanticTokens/range` uses the same classes and legend as
the full request. Tokens spanning lines are split at each line break.
A nonempty UTF-16 range returns each overlapping segment in full, with
the first position relative to the start of the document. Empty ranges
return no tokens. Both requests fit up to 19,998 segments in the JSON
node budget. Larger replies and lexical exhaustion report a resource
error. Clients can request a smaller region even when the whole document
exceeds the reply budget. Token deltas are not implemented.

Proof actions resolve the selection before proof search. Columns past the
line end clamp to that end. Invalid lines, reversed ranges, and positions
splitting a UTF-16 surrogate pair are rejected. A cursor at either end of a
goal selects it. A nonempty range must overlap the goal.

Proof actions reuse the document's proof query and return an edit for its exact
version only after all proposed goal replacements pass ordinary type checking.
The server never applies the edit itself. Clients must support code-action
literals and versioned `documentChanges`; otherwise this capability is omitted.
Search and output limits apply even when no candidate is found.

Goals come from an editor-only check of the same version and imports, in
which every `?` and `{! … !}` of the document stays open as a frozen
metavariable, so the checker reaches the goals after it. The goal list is
computed on request, once per source and check. It never replaces the
published diagnostics, which keep reporting each goal as `unsolved goal`.
The [`Goals`](../semantics/goals/goals.mli) library prints them, and
`ag2o/abbreviations` serves the [input table](../input/README.md).

Only implemented capabilities are advertised. The server checks the same Agda
subset as `ag2o check`; the [roadmap](../roadmap.md) tracks what is supported.
Completion and preemptive cancellation are not implemented. The session
handles one bounded message before the next. A host that knows another
document change is already waiting passes `defer` to `Lsp.handle`: the change
is applied without a check, so a burst of typing is checked and published
once, at its last version, as a serial session would have published last.
Every other message first publishes the deferred checks, so requests see
checked documents in arrival order. The native CLI's reader thread queues the
editor's messages and defers a change when the next queued message is
another change. `Lsp.run ?ready` does the same for a host that can tell
whether input is waiting, reading up to 1,024 messages and 64 MiB ahead, and
also answers a request cancelled with `$/cancelRequest` while it waited with
`RequestCancelled` (-32800) without doing its work; a cancellation that
arrives after the request was handled changes nothing.

Each module has a safe model beside it. `lsp` proves that an exited session
processes nothing, that exit code 0 is reached only from the shutdown phase,
and that the code is 0 or 1. `sync` proves that versions never go back, that a
stale or repeated message changes nothing and that a range uses the current
snapshot within a batch. It also bounds the work of a successful replay.
`schedule` proves that checking a burst of changes once publishes, last, what
the serial session publishes last, with at most one check, and that
cancellation neither drops nor reorders a queued message and marks the
request it names. `schedule_test.ml` compares randomized edit sessions read
ahead with serial ones. `sync_utf16` proves that applying UTF-16 range edits at the corresponding
UTF-8 byte offsets produces the bytes a full replacement would send.
`sync_utf16_test.ml` checks native edits against an independent reference.
`sync_recheck_test.ml` compares rechecks with fresh sessions after randomized
import edits. `document_imports` models overlay precedence and
ordered search, and proves that re-checking only the documents whose
recorded paths include an edited one leaves every document with a fresh
check's result, and that those documents import the edited one. `wire` proves that bounded text stays within its budget, is a prefix of
the text, and is the whole text when it fits. `outline` proves that the flat
outline preserves source order and lists every declared name once.
`navigate` proves that the cursor rule prefers the name under the cursor and
that an embedded module always opens as its builtin document. `highlight`
proves that decoding the relative encoding of tokens in source order gives
back every position. `edits`
proves that editor positions are strictly ordered and that overlap is
symmetric and excludes ranges that only meet. The named cases and the
entrypoint's subprocess test are further evidence; none of this is a proof of
protocol or I/O refinement.
