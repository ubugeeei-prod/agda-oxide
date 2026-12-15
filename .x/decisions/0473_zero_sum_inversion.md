# Invert a sum that returns its fixed addend

`Data.Integer.Properties` at 586:53 needs `ℕ.m<n+m m z<s : m < suc m`.
After the successor is peeled, the unifier is left with `_k + m ≟ m`,
where `m` is a variable. `invert_successor_sum` handled only a result
that is a successor, so the equation stayed open and 15 modules stopped
at an unsolved implicit argument.

Pinned Agda 2.8.0 solves `_ + m ≡ m`, `_ + m ≡ suc m`, and
`suc _ + m ≡ suc m`. It leaves `_ + (m + m) ≡ m + m` and
`_ + suc m ≡ suc m` unsolved. agx now solves `_ + m ≟ m` with zero when
`m` is a variable, the only addend for which a successor cannot appear.
The other forms keep their previous outcome: the probes for
`_ + (m + m)`, `_ + suc m`, `_ + m ≟ n`, and `m + _ ≟ m` are all still
rejected. The unifier lane agreed to this change in
`invert_successor_sum`.

`Data.Integer.Properties` now stops at 1344:15, an unsolved implicit
argument of `comm∧idˡ⇒idʳ`.

## Specification

Module `ZeroSum` of [`unify.agda`](../../agda-oxide/semantics/core/unify/unify.agda)
proves on ℕ with Agda's clauses for addition that zero solves `x + m ≡ m`
for every m (`zero-solves`) and that no other x does (`only-zero`). The
assignment therefore loses no solution, whatever m later becomes. This is
a specification proof about addition, not a proof about `unify.ml`; the
cases in `metas_test.ml` check the implementation.
