# Accept Level as the type of an untyped binder under --level-universe

TypeTopology's `TypeTopology/WeaklyCompactTypes.lagda` declares
`clopen-projections-∃-compact : ∀ {𝓤 𝓦} (X : 𝓤 ̇ ) → …` and uses `𝓦` only in
its clause, as `𝟙 {𝓦}`. With `--level-universe` the codomain leaves the
binder's type open, so its sort was fixed as `Set ℓ` for a fresh `ℓ`.
The clause then solves the type to `Level : LevelUniv`, and the binder
obligation failed with `LevelUniv !=< Set _`. Agda 2.8.0 gives the binder
a type over a sort metavariable and accepts the module. Forty-one unchecked
TypeTopology modules import it.

Follow the existing rule for the cubical interval. When a binder
obligation finds `Level` under `--level-universe` and the expected sort is
`Set ℓ`, equate `ℓ` with zero and accept. Only the sort of the function
type reads that level, and a signature's sort is unused. A binder that
nothing determines stays an unsolved metavariable, as in Agda.

The [regression](../../agda-oxide/semantics/elab/constraints/metas_function_sorts_test.ml)
accepts the reduced clause and rejects the unused binder. Agda 2.8.0 with
`--no-default-libraries` agrees on both.
