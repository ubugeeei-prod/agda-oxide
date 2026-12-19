# Restrict a codomain shared by an outer argument and a fresh binder

A generalized function `f` can first appear at `x` and later as
an argument of a nondependent recursor. This leaves an equation
`?B Γ x = ?B Γ z` at a fresh binder `z`. The type of the generalized
function cannot depend on the later choice of `x`.

Reuse the level cycle check's scope and independence guards. Require
a type obligation in the outer context with the exact application at
the written variable, drop only the final argument and retry the
equation before collecting inherited types. Leave guarded equations
and retained scopes intact.

Agda 2.8.0 with double checking and the native test both accept the
recursor law using its supplied rule and reject a reflexivity proof.
Equality's `Modality.Basics` advances from line 2262 to an unsolved
implicit argument at 3084. Under concurrent load, mean CPU time fell
5.6% for Substitution and rose 4.4% for Function-universe. Mean
instruction counts changed by less than 0.1% in both controls.

See the [control measurements](../bench/history/2026_12_19_constant_generalized_codomain/README.md).
