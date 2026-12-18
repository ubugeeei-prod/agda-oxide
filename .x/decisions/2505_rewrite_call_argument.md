# Transport an enclosing proof used in a global call

MLTT.Statics.Misc uses a local rewrite of list associativity. Its
right-hand side passes the enclosing derivation to a top-level lemma.
[Terminal capture](1502_terminal_rewrite_capture.md) previously
considered only a variable returned directly.

Consider direct variable arguments of a global head with no captured
prefix. A local where block may contain plain opens. Select the first
enclosing argument whose type changes and give the generated helper
a fresh argument at the abstracted type. The helper telescope and
the generated call still have to typecheck. Keep the original slots
for sibling calls and exclude a capture needed by the equation.
This does not implement simultaneous transport of several captures.

The positive global call passes with Agda 2.8.0 double checking.
Tests reject an omitted rewrite, a changed index and the original
sibling counterexample. The release checker accepts the unmodified
Misc module. A global Agda double check stops in the imported
Full.agda at line 191 with HidingMismatch before reaching this clause.

See the [control measurements](../bench/history/2026_12_18_rewrite_call_argument/README.md).
