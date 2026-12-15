# Keep syntax and editor module names local

Follow [the module naming convention](1801_module_origins.md) in the
lexer, parser, editor, scalar backend and related tests. Bind each short
name where the reader can see its origin. For instance, the two lexer
scanners become Agda and Markup. The editor uses Imports for document
imports and the scalar backend uses Hir for the checked representation.
Keep StaticMap local to the builtin lookup and Names local to the scope
test. A cursor or record type annotation lets the parser read and
construct fields without repeating the module on every field.

Keep the existing module names in installed interfaces and single test
registrations. Grammar and Library infer their public interfaces, so their
private helper references stay explicit where a top-level alias would
become an export. The I/O audit requires direct Json_rpc references in
production libraries. No source files or Agda modules change names.

On arm64 macOS with pinned OxCaml, compare the changes with `666622c2a`.
The same 346 named cases passed in the five scoped suites. Six framed
stdio replays produced identical bytes in all 1,285 responses, totaling
585,270 bytes. They cover navigation, document links, selection ranges,
semantic tokens and resource limits. The inferred Grammar, Library and
Scope signatures matched. The `otool -s __TEXT __text` output matched for
all 32 production implementation objects in scope. The import, production
I/O, formatting and 666-line checks passed.
