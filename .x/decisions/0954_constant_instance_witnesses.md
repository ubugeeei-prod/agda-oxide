# Compare direct constant instance witnesses

In standard-library v2.4, System.FilePath.Posix line 110 compares
`coerce-fun` with `coerce-refl`. Both give the constructor `TrustMe`.
The function coercion still has two prerequisites. At c98e88a5 the
applied term contained fresh instance metavariables and prevented the
comparison, even though the witness takes no arguments.

Agda 2.8.0 with `-v tc.instance:70` on the reduced
[function coercion](../../agda-oxide/semantics/elab/constraints/instances_test.ml)
lists a lambda returning the constructor. It compares two equal witnesses
in `dropSameCandidates`, keeps the first and checks its premises.
Reversing the declarations changes which prerequisites are required.

When a trial's applied candidate still has an open argument, walk only
a saturated spine of an unsealed ordinary function and the matching
sequence of binds. Use the literal nullary constructor of its body for
comparison, excluding rewrites of either head. Both walks charge the
step budget. This closed term survives rollback without retaining a
trial metavariable. Keep the original candidate for commitment, erasure
checks and all nested obligations. A split, an alias or a record with
fields still uses the [applied solution rule](0614_instances_under_module_parameters.md#solutions-compared-as-applied).

The native suite passed 76 cases. Agda and the four agx modes agreed
on both orders, on distinct constructors, on a missing premise in each
order and on a record with a nullary constructor. The recursive phantom
premise reached the depth limit in agx and in Agda with depth 8. An
unbounded-time run of that Agda probe was stopped. The
[open record example](../fixtures/owned/rejected/instances/unfolded_same_solution.agda)
still fails in agx. The [paired run](../bench/history/2026_12_13_constant_witnesses/README.md)
also checks the real consumers.
