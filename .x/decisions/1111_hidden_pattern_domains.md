# Postpone a hidden constructor split on an unknown domain

A pattern lambda may split two implicit arguments before the explicit
arguments determine their type. In Quiver.Reachability the carrier of
both hidden constructors comes from the later vertices. Follow written
hidden patterns while visibility agrees, instantiate each binder with
a fresh variable and wait if a split needs an unknown domain. Leave
insertion and coverage checks to the clause checker.

Agda 2.8.0 and all four evaluators agreed on three positive cases and
two rejections for incomplete clauses and an ill-typed branch. The
[expression specification](../../agda-oxide/semantics/elab/expressions/expression.agda)
includes a computation by reflexivity with two hidden splits. All 194
definitions checked. The [prefix through makeUnique](../bench/history/2026_12_13_path_helpers/README.md)
checks 50 definitions. The full source still exceeds the default budget.
