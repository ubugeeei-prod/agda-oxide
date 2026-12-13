# Keep the endpoints of a mapped equality available to its proof

In `cong f (trans p q)`, the expected equality can determine the input
endpoints needed to infer hidden arguments of `p`. Previously the
planner reached a dependent argument and checked all remaining inputs
before comparing the result. In the weakening lemma from logrel-mltt
this attempted to compare a variable substitution with a composition
whose operands were both unknown.

Recognize the remaining telescope `{x y} → x ≡ y → f x ≡ f y` by its
binder positions and the builtin equality head in the input, output
and expected type. This matches the type of congruence independently
of its name or the syntax of the function being applied. Keep the
existing handling for delayed operands. Otherwise check the explicit,
relevant, non-erased function, instantiate the closure with its value
and continue the application plan through the hidden binders.

The ordinary result comparison runs before checking the proof. It
gains no injectivity rule for the mapped function. A constant map can
leave hidden values undetermined. Those still need solutions, and the
complete proof still needs to check against the instantiated relation.

[Measurements and differential tests](../bench/history/2026_12_14_congruence_endpoints/README.md)
record the cost and two outstanding cases involving written hidden
arguments and a constant map.
