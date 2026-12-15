# Preserve the parent parameters of a copied record module

In [Graded Type Theory](https://github.com/graded-type-theory/graded-type-theory/blob/fbe73619ae020bee2ca5caabf97903d1eef5df7d/Graded/Modality/Instances/Nat.agda#L233)
a partial application of `Graded.FullReduction.Assumptions` leaves a
parameter to supply when opening its `Full-reduction-assumptions` record.
The projection itself takes hidden parameters. Using that type to parse
the module arguments drops the remaining explicit binder.

Keep the projection's callable type. For the separate section type,
read the remaining parent binders from the original module telescope.
Copy only their visibility onto the instantiated domains. Stop before
the record's own parameters. Restrict this to a direct member with a
receiver beyond the parent parameters. Re-exports may have a different
telescope. Charge traversal against the step and recursion budgets.

With Agda 2.8.0 and `--double-check`, after `open M Nat` for a module
`M (A : Set) (a : A)`, both `open R _ r` and `open R zero r` pass.
Both `open R r` and `open R {zero} r` fail. Previously the checker
reversed those four results. The [regression](../../agda-oxide/semantics/elab/declarations/applied_modules_test.ml)
also supplies a parameter on the record itself that must stay implicit.
The [replay](../bench/history/2026_12_15_record_module_visibility/README.md)
leaves a later mismatch in Nat-plus-infinity open.
