# Let path macros inspect the endpoints of transport

Cubical f92da774 uses `subst P (solve! R) z` in
`Algebra/CommRing/Ideal/Base.agda` at line 84. Checking the dependent
family ended application planning early. The macro then inspected a
path whose endpoints were both unsolved. Delaying the macro alone
still failed. At line 135 the predicate returns a packaged proposition
and precedes the implicit endpoints.

Continue planning after a dependent function operand when a macro
and another operand follow. Use the ordinary macro lookup with local
shadowing. Delay a macro proof against a path until the other eager
arguments and the expected result have constrained its endpoints.
Construct the application in source order, retaining the usual
unification and reflection checks. No incomplete term becomes a
successful reflection. Other blocked macros may still require work.

The regression in
[head_operands_test.ml](../../agda-oxide/semantics/elab/expressions/head_operands_test.ml)
failed with a withheld reflection before the change. Agda 2.8.0 and
all four evaluation modes accept the two binder orders in isolation
and reject a proof of zero equals zero used for zero equals one.
Agda also accepts the combined test with 144 extra copies of the
direct proof. All modes check its 154 definitions with 19,180 steps
and report resource exhaustion with 19,179. The original ideal file
checks all 169 definitions in reference mode.

[Paired observations](../bench/history/2026_12_16_path_macro_operands/README.md)
cover a working solver and a group proof.
