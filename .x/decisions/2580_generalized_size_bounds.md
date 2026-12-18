# Preserve a named size during generalization

The check of Colist's bisimilarity constructor compared Size by
equality with Size< ∞ after generalization. The core check now uses
the size coercion on the actual argument for a size target. This
also lets a size i inhabit Size< (↑ i) after generalization.

An independent negative test found an earlier problem. The fast
type comparison tried to solve a written bound i to infinity in
`P i i` for `P : (j : Size) → Size< j → Set`. That removed the
generalized parameter and admitted an invalid declaration. Refuse
that shortcut when a component of the upper bound is a named size
in the current generalization. The value comparison and ordinary
constraint solver must establish the bound.

Agda 2.8.0 and the release checker reject the self-bound and accept
the infinite and successor bounds. An explicit application of the
constructor checks that the size parameter survived. All 39 size
tests and the differential passed. Colist now stops in the sum
eliminator at line 401 and remains uncounted.

See the [controls](../bench/history/2026_12_19_generalized_size_bounds/README.md).
