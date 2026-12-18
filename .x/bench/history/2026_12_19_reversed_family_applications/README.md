# Reversed lines at applied rigid types

Agda 2.8.0 and release B accept `p ~⟨⟩ p ∎` at `p : P x` using
Cubical Mini's Foundations.Base. Release A (9a30ef7ed) leaves the
family implicit. Foundations.IdentitySystem.Base advances from
J-refl at line 62 to overlapping instances at line 99. No count changes.

Both releases agree on the 88 recorded Cubical Mini files. The
[alternating runs](controls.tsv) checked Foundations/Equiv/Fibrewise.agda
with one job, the src root, compact diagnostics and reference evaluation.
All reported 34 definitions. Mean user CPU was 0.705 and 0.700 seconds
at 0.01 second resolution. Peak resident sizes were 71,450,624 and
71,663,616 bytes. The unification, metas, instances and expression
suites passed.
