# Project the transported action of a natural transformation

In [Currying](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Categories/Instances/Functors/Currying.agda#L132),
the triangle identity observes the action of a transported natural
transformation. Two reductions were stuck.

1. A function field can precede a law that mentions it. When its own type
   is independent of the record variable, keep its Pi domain and universe
   in the same transport metadata as an independent application. The
   evaluator still requires record eta and a matching projection for this
   case. Explicit non-pattern no-eta records keep their existing rule.
2. The second projection of a transported pair can use a named family.
   Match a visible ordinary function with just enough application arguments
   to leave one plain binder over a body which omits that binder. Charge
   the traversal, disallow rewriting and operand capture, then apply the
   actual family to the unused operand. Keep the original face and pair.
   The universe of the result must also be independent. Splits and
   dependent bodies stay on the existing filler path.

In [the safe specification](../../agda-oxide/semantics/core/eval/eval.agda),
`EtaField.pointwise` and `independent` compare the resulting actions
assuming well-typed laws. `NamedFamily.Along.omit` assumes equality with
a constant family and transports the side premise along this equality.
These lemmas model the two reductions. Relating arbitrary evaluator trees
to that equality remains open.

[Controls and measurements](../bench/history/2026_12_15_curried_transport/README.md)
cover both rules and three rejected equalities.
