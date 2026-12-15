# Check reflected constructor roles where their bindings are declared

User modules can supply the reflection datatypes. The order of constructors
is immaterial and mutually recursive types need not have builtin names
yet when the parent is first declared. Check closed parent types and the
multiset of arities at the parent pragma. At each constructor pragma,
select by parent first, require one candidate, then compare its entire
type including visibility, relevance, erasure and ordered argument types.
Resolve recursive field types against the current builtin environment.
ARG and ABS each have a unique constructor whose parameter telescope,
annotation, payload and result are checked together with the parent.

The check covers the datatype roles in pragmas.ml. Keep the embedded
restriction on the TC monad and its operations. Quoting a pattern lambda
in reflection.definitions still yields a generated definition in place
of its reflected clauses. That file is excluded.

The [specification](../../agda-oxide/semantics/elab/declarations/pragmas.agda)
models field conversion by equivalence class identity. Its soundness and
completeness results concern selection after lookup. They assume these
classes are already available. Agda 2.8.0 with --safe --without-K
--double-check and each Ag2O mode checked the specification (176 definitions
in Ag2O). Ignoring the parent, dropping field type comparison, or accepting
the first ambiguous candidate broke the proofs in all five checks with
the examples removed. See the [source checks](../bench/history/2026_12_15_reflection_roles/README.md).
