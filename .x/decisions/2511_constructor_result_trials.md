# Compare partial constructor results during instance trials

In STLCSubst the argument `v` of `q v` has an expected function type.
The instance trial learns its result type, but looking only at the
function head missed the blocked metavariable. Inspect the result under
fresh rigid arguments both when identifying a blocker and when replaying
it after a candidate solves the meta. The selected constructor and its
operands still require ordinary checking.

Agda 2.8.0 with double checking accepts the reduced case with one viable
result and rejects the ambiguous variant. The release checker agrees
and checks all 244 definitions of STLCSubst/Statics/Properties/Ops.agda.

See the [control measurements](../bench/history/2026_12_18_constructor_result_trials/README.md).
