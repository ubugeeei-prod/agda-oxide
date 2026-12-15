# Separate typed argument comparison from ordinary conversion

Comparing values at a known type opens dependent fields, compares proofs
and can use singleton inhabitants. Keep these rules and their recursive
calls together in Unify_arguments. Connect the untyped comparison, rollback
and face operations once at module initialization. Keep the original Unify
entry points and local callback modes. The public signature inferred by
OxCaml is byte-identical to the one at fea02b88f.

The 252-case test transcript and allocation checks match. The existing
Agda models describe selected argument laws. The native singleton, face
and conversion tests exercise the implementation. The rest of the
recursive conversion group is still being separated.

[Measurements](../bench/history/2026_12_15_typed_arguments/README.md)

The printed interface comparison missed the inferred portability of the
functor inputs. The parallel declaration checker failed to build at
`Metas.finish_declaration` on d7c5fcc78. Require portable conversion
operations in the functor signature. Compile both `equate_types` and
`retry` as portable values in the focused tests to catch this earlier.
