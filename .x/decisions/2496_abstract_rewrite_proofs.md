# Register checked abstract rewrite proofs

A sealed function lacks a visible case tree, just like a declaration
awaiting its clauses. When checking a REWRITE pragma, distinguish
a completed abstract proof by its stored tree. Inspect its public
type as usual without revealing the body. Keep the original warning
for a missing implementation.

Agda 2.8.0 with `--double-check` and the local checker reduce the
successor case of an abstract identity using the registered proof.
The zero case still fails. Rewriting, declaration and differential
tests pass. The Abstract Binding Trees fixture also needs the
projection eligibility check for a function-valued domain. Its
count stays unchanged.

See the [control measurements](../bench/history/2026_12_18_abstract_rewrite_proofs/README.md).
