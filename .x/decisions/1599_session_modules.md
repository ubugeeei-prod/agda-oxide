# 1599. Give session state and scope operations separate owners

The 2,340-line Session combined the definitions of language entities,
mutable checking state, operations on local contexts, name resolution,
and the rules for unfolding and checking types. Keep the existing
`agx-semantics.session` entry point. Its four internal predecessors
provide the entities, state, context operations and scope operations
in dependency order. Including each predecessor preserves type identity
and calls through Session. The longest unit has 561 lines.
The retained session record and its local type dependencies live together
in session_entities.ml. Move the I/O audit and callback rejection test
to that file. All 31 verifier cases and the production audit passed.

For an unqualified identifier, read the spelling once when checking
local shadowing and looking up the global entry. Qualified names still
follow the module path. Keep the token and entry accessors inline.
[Paired measurements](../bench/history/2026_12_15_session_modules/README.md)
include the first split and the small allocation increase that persists
for recursive instances.

The single native executable retains all eight existing cases in order
and adds constructor alias erasure and ordering. The four proof siblings
and the root retain 74 definitions in total. Agda 2.8.0 checked the
safe root with double checking and ignored interfaces. Ag2O checked the
five inputs in reference, cached, projection and native modes.
