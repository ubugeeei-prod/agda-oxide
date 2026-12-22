# Retain written equality goals over module parameters

The first example in Equality's Tactic.By.Propositional asks a macro
to inspect both operands of a goal inside a parameterized module. The
value alone loses the addition on the left. Recover the declaration's
signature for a direct initial hole at the same environment, with a
nonempty module prefix, no exposed patterns, no shadowing and ordinary
reduction. Use the existing slot, instantiation and conversion checks.
Keep other goal forms on their existing paths.

An early trial also matched a captured let binding whose annotation
must keep the projected relation head. The existing test caught it.
Exclude shadowing and keep that test unchanged.

Agda 2.8.0 with double checking and all four release evaluator modes
agree on the reproducer. The macro recognizes the written sum in
`0 + x ≡ x`, rejects a bare left variable and cannot prove
`1 + x ≡ x` with reflexivity. The pinned module still stops at
133:15 on inspection after unification. No file is credited.

See the [control measurements](../bench/history/2026_12_22_module_equality_goals/README.md).
