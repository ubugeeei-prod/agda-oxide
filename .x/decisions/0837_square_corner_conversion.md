# Keep the first corner fixed when transposing a square

[0705](0705_square_endpoint_oracle.md) records different outcomes of
the ordinary and internal Agda checks for
`Cubical.Foundations.Equiv.Properties:195`. In the open expression,
write `g` for `s .fst`. The first edge `cong f (η x)` runs from
`f (g (f x))` to `f x`. Transposition makes this edge a column and
keeps its first corner. The explicit `a₀₀ = f x` instead supplies the
edge's other endpoint.

Extend the [path endpoint specification](../../agda-oxide/semantics/core/eval/eval.agda)
with `PathEndpoints.Boundary`. Each edge must agree with its two
corners. `flip` exchanges rows and columns, and `first-unique` shows
that any two first corners for a given edge have equal denotations.

`SquareCorner` interprets the values as open neutral forms. It supplies
lines for both `η x` and `ε (f x)`. The line from `g (f x)` to `x`
does not identify those two forms by computation. In this model the
first edge rules out the written corner regardless of the other edges.
For the eta-expanded edge, `substitute-first` yields `f x` using the
written endpoint, while `reduce-first` yields `f (g (f x))` from
the body. `disagree` separates these results. With the inferred
corner, the four edges fit before and after transposition, and
`agree` proves commutation at either endpoint.

Agda 2.8.0 and agx check the model under `--safe --without-K`.
This example concerns the ordering of reduction and substitution in
the model. It does not construct a square filler, characterize all
Cubical conversions or establish a soundness result about either
checker. The separate dependent-pair constraint in 0705 remains open.
