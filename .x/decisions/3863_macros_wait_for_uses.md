# Check the body of a local definition after its use when a macro needs it

`Localisation/Base` of upstream Cubical failed twice where a proof macro inspects a
goal that later input determines.

## A local proof with an open signature

```agda
+ₗ-comm x y = path
  where
  path : [ r₁ , s₁ , p₁ ] ≡ [ r₂ , s₂ , p₂ ]
  path = cong [_] (ΣPathP (solve! R' , Σ≡Prop … ))
```

The relation of the quotient is an implicit argument of the signature, and only the
use of `path` determines it. The macro then sees a path with an open endpoint.
Upstream postpones the macro alone. Here a definition whose signature has open
metavariables can already wait for its use when a case split is stuck. The same
wait now covers a proof macro as an operand of the body, when the goal of the macro
is a path with an open end. The solutions of the first attempt are undone, and the
whole body is checked again after the use.

Only a body that can wait raises this. The state records the nesting of that body,
so a macro in a nested definition does not postpone the enclosing one. A definition
that nothing uses is still checked at the end of its block, where the open goal is an
error.

## A proof about a relation

```agda
eq/ _ _ ((1r , containsOne) , solve! R')
```

The type of the last argument is `R a b` for the two sides `a` and `b`. The sides are
written `_`, and the result of the constructor gives them. When the last explicit
argument of a constructor contains a macro and the expected type is a path, the
constructor is applied to the sides first and its result type is compared, before the
proof is checked.

## Tried and rejected

- Postponing the macro argument alone inside the tuple. The tuple is one operand, and
  the dependent sides kept the written order.
- Reordering the arguments by the operand planner. It had no effect for the same
  reason.

## Tests

`head_macros_test.ml` checks both forms with a macro that blocks until its goal is
known. A wrong endpoint, a definition whose use leaves the goal open and a false
relation are still rejected.

[Measurements](../bench/history/2026_12_25_localisation_base/README.md).
