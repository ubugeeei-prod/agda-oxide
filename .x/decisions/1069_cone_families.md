# 1069. Infer families over a pair and check a map before its consumer

Two applications of is-torsorial-Eq-structure in agda-unimath left the
family D unsolved. The first equation is of the form
`?D Γ (fst t) (snd t) k = Σ (C t) (Q t k)`. The second mentions the
whole pair inside a partially applied global. Use the existing pair
renaming under these heads. Look past trailing bare variables and
invert the entire spine, including those variables. Require both fields
from the same relevant eta record. Keep the scope and occurs checks.
Reduced controls exercise reversed, repeated and mixed-source projections.

The next failure, at line 486, was a call checked under an inserted
hidden binder. The binder's unknown type can contain instance fields.
When a final explicit map shares the very same unknown domain, check
it first to determine that domain. Retain the argument order in the
term. Check for competing instances in the resolved scope. On a
reduced example with a competing field the two checkers agree on
rejection but report different diagnostics.

TypeTopology's UF.UA-FunExt instead needs `?F Γ (x , y) z = A`.
Reuse the [independent parameter rule](1065_independent_family.md).
Remove the fields from the inverse, retain the original positions of
Γ and account for the extra binder. Reject a repeated, out-of-scope
or ambiguous result, including z itself.

## Cubical computation

Extend [the constant motive rule](1034_circle_composition.md) to a
recursor with fixed arguments before the first split. Follow the
ordinary binders in the checked tree and instantiate their codomains.
For this new case require a universe result, a path branch and no
remaining arguments. Apply the same prefix to the sides and the base.

In a reduced circle example, mapping a composition through the recursor
now computes on a type line. Changing the line is rejected. The full
winding-number test in Cubical.Data.Equality.S1 still fails on line 88.
Transporting an indexed equality and eliminating it requires further
work on generated transport clauses. Directly identifying the resulting
neutral terms with the original path fails in Agda 2.8.0 as well.

See the [checks and paired timings](../bench/history/2026_12_13_cones/README.md).
