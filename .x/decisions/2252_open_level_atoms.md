# Strengthen only the open atoms of a codomain level

[Decision 1070](1070_level_sums_and_binders.md) keeps a function type
dependent when its codomain level contains the bound level itself. A
binder that does not occur still strengthened the whole join. In
TypeTopology's `UF/Size.lagda`, `Shulman's-Splitting-Construction`
binds `{𝓤 𝓥 : Universe}`. At the unused `𝓥` binder the codomain level
was `lsuc 𝓤 ⊔ ?m`, and it became one fresh metavariable. The `𝓤` binder
then saw only an open level, strengthened it again and inferred
`Set _` where Agda 2.8.0 infers `Setω`.

Replace only the unsolved metavariable atoms of the join with a fresh
level that cannot mention the bound variable. Keep the constant and the
other atoms in the result. A join with no rigid part, or one that is a
single metavariable, follows the existing path, including the record
of sorts left to be inferred. This is closer to Agda's `piSort'`, which
inspects each occurrence and does not replace rigid ones.

The [regression](../../agda-oxide/semantics/elab/constraints/metas_function_sorts_test.ml)
uses a pair over a relation whose level is still open. Agda 2.8.0 with
`--no-default-libraries` and Ag2O agree on three accepted signatures in
`Setω` and `Set₁` and two rejections. After this change, the isolated
declaration from `UF/Size.lagda` checks. The whole module still needs
the conversion work recorded separately.

## Follow-up

Equating only the open atoms with the fresh level fixed a metavariable's
scope too early. In stdlib-classes' `Class/Monad/Core.agda` the hidden
argument of `return` in a monad law then stayed unsolved, which blocked
50 recorded files. Equate the whole join with the fresh level as before,
and only build the result as the maximum of that level and the rigid
summands. Both reduced cases now agree with Agda 2.8.0.
