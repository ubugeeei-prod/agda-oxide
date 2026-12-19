# 2715. Proof macros inside a chain suffix

In a chain of overloaded relations the first step can leave the
relation of the next step open. Retain the three explicit operands
of that inner step for the same planning as a known path. Require a
direct proof macro and check the relation and its instance normally.

Agda 2.8.0 and the release both accept the nested marked proof and
reject a proof with the wrong endpoints. Data.Nat.Solver reaches a
reverse step on line 48, where the tactic still sees a withheld term. See the
[control](../bench/history/2026_12_19_nested_path_macros/README.md).
