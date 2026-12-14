# 1357. Check where recursion in the captured variable telescope

Agda 2.8.0 lifts a `where` helper over the enclosing clause's variables.
A name introduced by an as-pattern is an expression in those variables.
For example, in `f (suc (whole@(suc n)))`, a helper that calls `f whole`
really calls `f (suc n)`. At the default termination depth, Agda loses
the increase from rebuilding `suc n` after reaching the helper. At depth
two it can combine that increase with the two constructors of descent
on the way to the helper.

Ag2O's lifted runtime function still uses the full checked context,
including its defined slots. Give those slots their original values in
the termination environment. Leave their rows and columns unknown in the
size-change matrices so the runtime slots contribute no independent
evidence of descent. The mapping lives with the current termination
group. A function's ordinary parameters and the bound variables of
the enclosing patterns still participate in the matrices.

Record the mapping over the prefix captured by a source `where` block.
The elaborator also introduces parameters while preparing copatterns and
pattern lambdas. Those parameters retain their usual termination rules.

The [owned rejection](../fixtures/owned/features/ch26_termination_checking/ex40_reject_helper_through_alias.agda)
now fails during termination checking. The regression test compares a
variable, an as-pattern name and its explicit reconstruction, and also
checks the larger termination depth.
