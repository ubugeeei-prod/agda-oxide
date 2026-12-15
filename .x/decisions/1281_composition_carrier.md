# Observe the solved carrier of a homogeneous composition

[The Hopf map computation](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Experiments/ZCohomologyOld/KcompPrelims.agda#L172)
uses substitution over a composite path. A split on the suspension
has to see a homogeneous composition at the same suspension type.
The spine retains the original carrier argument. That argument can
still be a metavariable whose solution already names the suspension.

In [the evaluator](../../agda-oxide/semantics/core/eval/eval.ml) keep the
direct datatype check. For a solved metavariable at the registered
`hcomp` primitive, charge a step and force its carrier. Require the
resulting definition to match the datatype being split. The existing
composition rule still checks the path branch, motive and visibility.
No solution is assigned. Unresolved or mismatched carriers stay stuck
with the original arguments. The new observation is disabled during
operand capture and user rewriting.

[Regression tests](../../agda-oxide/semantics/elab/driver/elab_test.ml)
compare inferred and explicit carriers and reject a wrong image, an
unsolved point, a different endpoint and dropping an open composition.
[Measurements and controls](../bench/history/2026_12_14_composition_carrier/README.md)
include a change of face. The next importer, `Properties`, still
stops on a separate comparison at 206:34.
