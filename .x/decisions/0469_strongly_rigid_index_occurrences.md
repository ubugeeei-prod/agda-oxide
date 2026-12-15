# Report a cycle only for a strongly rigid occurrence

`unify_indices` in [`indices.ml`](../../agda-oxide/semantics/elab/constraints/indices.ml)
solves an equation `x = t` with x a flexible variable. Before this change
it reported `Impossible` whenever `mentions` found x anywhere in t and t
was headed by a constructor. Under `--safe --without-K` that refuted
`n ≡ suc (pred n)`, which n = 1 solves, so `never n ()` checked and
`never 1 refl : ⊥` followed. Pinned Agda 2.8.0 rejects the absurd
pattern with `UnsolvedConstraints` (`Is empty: n ≡ suc (pred n) (stuck)`).
The same shortcut accepted `b ≡ box (unbox b)` for an eta record `Box`.
Eta makes that equation reflexive, so `same (box 0) refl` gave ⊥ as well.

## Decision

`occurs_strongly_rigid` decides the cycle rule. It is the boolean check
`rigid?` of module `Occurs` in
[`indices.agda`](../../agda-oxide/semantics/elab/constraints/indices.agda), whose
`true` answers `decided-cycle` proves sound
([record 0442](0442_strongly_rigid_cycles.md)). From the constructor at
the root, it descends only into fully applied constructors of datatypes
that are not records. It answers `true` only when it reaches the bare
variable. Each value is forced to weak-head normal form before it is
classified, as Agda's `forceNotFree` does before the `Cycle` step. After
reduction `pred n` is still stuck. Every other occurrence of x leaves the
equation `Stuck` with the existing `x occurs in t` reason. This covers
occurrences under a stuck application, a projection, a lambda, a
metavariable, a partially applied constructor, or a record constructor.
Irrelevant fields hold the erased value and mention no variable.

Agda's own rule
(`Agda.TypeChecking.Rules.LHS.Unify.dataStrategy` and
`Agda.TypeChecking.Free.Lazy`) uses the same strongly rigid occurrence:
`Def`, `Var` spines, `Lam`, and `MetaV` destroy strong rigidity, and an
inductive constructor applied to fewer arguments than its fields does too.
Among multiple occurrences, one strongly rigid occurrence suffices, so
`xs ≡ pred n ∷ xs` is still a cycle.

Constructor-vs-constructor decomposition already recurses through
`unify_indices`, so `suc n ≡ suc (suc n)` reaches `n ≡ suc n` and stays
impossible. `solve_symbolic` and `dependent_equations` reject any
mentioning substitution with `None`. They never report impossibility,
so they need no change.

## Divergence kept

Agda eta-expands a record variable before its cycle check, so it
accepts `eta : (b : Box) → b ≡ box (suc (unbox b)) → ⊥` with `eta b ()`.
The spec covers inductive data only, and record 0442 asks that
constructors outside it be left undecided. Record constructors are not
followed, so agx now leaves this equation
undecided and rejects the clause. That is incomplete, not unsound. It
stays open until the model covers eta records. Agda's coinductive record
constructors are weakly rigid, and agx rejects coinductive records
anyway.

## Evidence

Owned fixtures were checked against pinned Agda 2.8.0 (`./x oracle` reads
the first-line headers):

| Fixture | Agda 2.8.0 | agx before | agx after |
| --- | --- | --- | --- |
| `rejected/unification/stuck_cycle.agda` (`n ≡ suc (pred n)`, proves ⊥) | UnsolvedConstraints | accepted | rejected: n occurs in suc (pred n) |
| `rejected/unification/nested_stuck_cycle.agda` (`n ≡ suc (suc (down n))`, proves ⊥) | UnsolvedConstraints | accepted | rejected |
| `rejected/unification/projection_cycle.agda` (`n ≡ suc (unbox (predBox n))`, proves ⊥) | UnsolvedConstraints | accepted | rejected |
| `rejected/unification/lambda_cycle.agda` (`t ≡ node (λ _ → t)`) | UnsolvedConstraints | accepted | rejected |
| `index_cycles.agda` (`n ≡ suc n`, `suc n ≡ suc (suc n)`, `xs ≡ pred n ∷ xs`, `n ≡ 1 + n`, literal cases) | accepted | accepted | accepted |


Corpus regression on 2026-12-11, using the standard library and
agda-categories with their manifest include roots, one `agx check` per
module (1,689 modules). The fix accepted 919 modules: 771 from the
standard library and 148 from agda-categories. No diagnostic anywhere
contains the new `occurs in` reason. Every module accepted in the
[b9fc2ca run](../bench/history/2026_12_11_fixture_compatibility_b9fc2ca/README.md)
is still accepted. `Data.Bool.Solver` timed out once at 120 s under a load
average near 100, and both binaries accepted it on a rerun. The base
commit's checker was run on one module for each distinct rejection
diagnostic, 161 modules in all. It gave the same exit status and the same
first diagnostic for each, so the change rejects no module that the base
accepts.

## Literal equations

The same unifier compared two literals with OCaml's structural `=`. A text
literal is a `Text (bytes, start)` slice. `primStringUncons "abc"` returns
its tail as `("abc", 1)`, which is not structurally equal to the literal
`("bc", 0)` even though both are the string "bc". The unifier reported
`Impossible` for `D (rest (primStringUncons "abc"))` against `d : D "bc"`,
so `bad ()` checked and `bad d : ⊥` followed, with K or without it.
Literals are now compared with `Core.equal_literals`, the same equality
that conversion uses.

Equal literals other than naturals were also deleted without regard to
`--without-K`. Agda reads a natural literal as its `zero`/`suc` form
(`eqConstructorForm`), so `3 = 3` is solved by injectivity and needs no K.
A string, character, or word literal has no constructor form, so Agda's
`literalStrategy` turns `l = l` into a `Deletion` step that K must allow.
Under `--without-K`, pinned Agda rejects `unique : (p : "a" ≡ "a") → p ≡ refl`
with `SplitError.UnificationStuck`. agx accepted it. Equal non-natural
literals now take the existing reflexive path, which reports the
equation as undecided without K.

| Fixture | Agda 2.8.0 | agx before | agx after |
| --- | --- | --- | --- |
| `rejected/unification/string_slice.agda` (proves ⊥) | ShouldBeEmpty | accepted | rejected: the constructor d applies |
| `rejected/unification/string_without_k.agda` | SplitError.UnificationStuck | accepted | rejected: without K |
| `rejected/unification/char_without_k.agda` | SplitError.UnificationStuck | accepted | rejected: without K |
| `unique : (p : 3 ≡ 3) → p ≡ refl` under `--without-K` (unit case) | accepted | accepted | accepted |

## Open

- The eta-record cycle above.
- Like before this change, `unify_indices` stops at the first stuck
  equation. Agda goes on to try later equations, so a later conflict can
  still exclude a case that agx leaves undecided. This is incomplete, not
  unsound.
