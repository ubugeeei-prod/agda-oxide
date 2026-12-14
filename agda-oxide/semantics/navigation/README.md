# Navigation index

Own what the names of one checked source refer to, for hover and go to
definition. Each occurrence is a UTF-8 byte span of the checked source with a
symbol: the name, its qualified name, its kind, its type as the checker prints
it, the defining module, the `BUILTIN` names bound to it, and its declaration
site. Sites in embedded builtin modules carry the `<builtin>/` path and the
embedded source, so an editor can open them as read-only documents under the
`agx-builtin:/Agda.Builtin.Nat.agda` URI scheme.

The index holds plain values. [`Check.run`](../check/check.mli) records the
occurrences when a caller passes `~navigate`, and `Check.navigation_index`
prints them into the index on first use, from what elaboration resolved
before checking stopped. [`resolutions`](../elab/resolutions.ml) records them;
see the [decision record](../../../.x/decisions/1293_checker_navigation_index.md)
for which resolutions are recorded and the bounds.

A lookup returns the innermost span containing a byte. The kept spans nest:
`build` drops empty spans, spans outside the source, and spans that partly
overlap a kept one, and keeps the latest recording of an exact span. A binary
search finds the last span starting at or before the byte; when that span
ends earlier, the answer is among its enclosing spans, which a parent chain
lists innermost first. `documentation` reads the comment written right before
a declaration's line: consecutive line comments or one block comment, but no
pragma.

The safe model in `navigation.agda` specifies the lookup as a linear search
and proves that it finds nothing only when no span contains the byte, and
that what it returns contains the byte and is no longer than any containing
span. It also proves that every span the index keeps lies within the source.
`navigation_test.ml` compares the native lookup with that linear search on
random span sets. Neither is a refinement proof of `navigation.ml`.
