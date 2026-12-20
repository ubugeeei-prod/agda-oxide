# 2925. Infer the source before splitting a relation into clauses

In Cubical composition a producer can determine the shared hidden input
of a consumer defined by clauses. Check that producer before splitting
patterns. For a two-level relation with an unknown domain and a later
clausal argument, retain the typed placeholder until the surrounding
application has supplied the witness. Then check the original clauses
against the resolved type, including all branch equations.

The paired examples agree with Agda, including rejection of a Nat in
a Bool branch. The focused native suites passed 1,056 cases and lint
passed. The four newly checked roots depend on the same AF definitions.

Can the same ordering help dependent eliminators with hidden inputs? See the
[measurements](../bench/history/2026_12_21_af_relations/README.md).
