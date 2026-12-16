# Hole synthesis: type arguments, hints and computed function types

The benchmark of [hole synthesis](../2026_12_16_hole_synthesis/README.md) and
[its components](../2026_12_16_hole_synthesis_components/README.md): every
goal of Agda 2.8.0's auto tests
`test/interaction/{Mimer-BasicLogic,Mimer-Misc,Auto-IndexedDatatypes,Auto-Modules}.agda`
with `Auto/Prelude.agda`, copied into a scratch directory. ag2o runs
`Fill.run` per goal in the bench process: one check that stops at the goal
and searches, then at most 8 complete checks of the edited document. Agda
answers `Cmd_autoOne` in one `agda --interaction` process, timed less a
process that only loads the file; it does not check its answers again.

```sh
dune build .x/bench/synthesis.exe
_build/default/.x/bench/synthesis.exe [--agda "$AGDA"] \
  "$DIR"/Mimer-BasicLogic.agda "$DIR"/Mimer-Misc.agda \
  "$DIR"/Auto-IndexedDatatypes.agda "$DIR"/Auto-Modules.agda
```

Each change measured in order at `0a1a9ad75` plus the commit that records
this:

| Change | ag2o goals | Goal it adds |
| --- | ---: | --- |
| Start (previous record) | 31 of 38 | |
| Function types read back as text | 33 | `h10` and `h1` through `RAA (A ∨ (A → ⊥)) …` |
| Locals of a not yet known domain fit any goal | 33 | `map f xs` instead of `map (λ y → f x) xs` |
| Type arguments solved last, type variables for the rest | 35 | `h4 = ∨-e A B C x h₁ h₂`, `h5` through `h4` |
| A local of the goal's function type, hints from `{! … !}` | 36 | `h11` with `{!∨-e ⊥-e!}` |
| A call whose result type computes to a function applied further | 37 | `eval σ e (eval σ e₁)` |

Times, three runs each:

| Where | ag2o | Agda's auto |
| --- | ---: | ---: |
| Blacksmith testbox, 32 vCPU, Ubuntu 24.04, pinned OxCaml, no Agda | 285–291 ms, 7.6 ms a goal | — |
| Apple M5 Pro, load average 20–29 | 736–834 ms | 199–539 ms beyond loading |

Outcomes against Agda (32 goals):

| Outcome | Goals |
| --- | ---: |
| Both fill | 32 |
| Only ag2o fills | 5 |
| Only Agda fills | 0 |
| Neither | 1 |

Every ag2o fill passed a complete check of the edited document; one
proposal was refused (`cong (λ x → R.f r b) refl`, an implicit argument
Agda cannot infer). The goal neither fills is `h6`, whose solution splits
`x` and then the inner `∨`; Agda's auto has no case split either. The five
goals only ag2o fills are `h4` and `h5` (Agda: no solution, as they ask
for a case split), `h11` (with its hints), `lookup x σ` and `p px`.

The per-goal rows of the testbox's third run:

| File | Line | ag2o ms | ag2o fill | fills | rejected | Agda auto |
| --- | ---: | ---: | --- | ---: | ---: | --- |
| Mimer-BasicLogic.agda | 13 | 2.6 | λ A x → x | 1 | 0 |  |
| Mimer-BasicLogic.agda | 17 | 7.1 | λ A B x y → y x | 6 | 0 |  |
| Mimer-BasicLogic.agda | 21 | 8.0 | λ A B x → ∧-i (_∧_.snd x) (_∧_.fst x) | 8 | 0 |  |
| Mimer-BasicLogic.agda | 25 | 5.5 | λ A B C x → ∧-i (_∧_.fst (_∧_.fst x)) (∧-i (_∧_.snd (_∧_.fst x)) (_∧_.snd x)) | 3 | 0 |  |
| Mimer-BasicLogic.agda | 30 | 5.1 | ∨-e A B C x h₁ h₂ | 3 | 0 |  |
| Mimer-BasicLogic.agda | 35 | 4.9 | h4 A B (B ∨ A) x ∨-i₂ ∨-i₁ | 2 | 0 |  |
| Mimer-BasicLogic.agda | 41 | 9.4 | none | 0 | 0 |  |
| Mimer-BasicLogic.agda | 50 | 7.8 | λ () | 8 | 0 |  |
| Mimer-BasicLogic.agda | 54 | 7.5 | λ A x y → y x | 8 | 0 |  |
| Mimer-BasicLogic.agda | 58 | 7.4 | λ A x y → x (λ z → z y) | 8 | 0 |  |
| Mimer-BasicLogic.agda | 63 | 27.7 | λ x A → x (A ∨ (A → ⊥)) (λ y → y (∨-i₂ (λ z → y (∨-i₁ z)))) | 8 | 0 |  |
| Mimer-BasicLogic.agda | 70 | 16.6 | λ x A y → ∨-e A (A → ⊥) A (x A) (λ z → z) (λ z → ⊥-e A (y z)) | 1 | 0 |  |
| Mimer-BasicLogic.agda | 77 | 11.0 | λ x → ∧-i (λ y → _∧_.fst (x y)) (λ y → _∧_.snd (x y)) | 1 | 0 |  |
| Mimer-BasicLogic.agda | 81 | 11.3 | λ x y → ∧-i (_∧_.fst x y) (_∧_.snd x y) | 1 | 0 |  |
| Mimer-BasicLogic.agda | 95 | 9.7 | λ x → Σ-i x record { } | 3 | 0 |  |
| Mimer-BasicLogic.agda | 99 | 11.8 | h14 (λ x → x) | 4 | 0 |  |
| Mimer-BasicLogic.agda | 103 | 9.7 | Σ-i (λ x → x) (λ x y → y) | 1 | 0 |  |
| Mimer-Misc.agda | 13 | 7.1 | λ () | 8 | 0 |  |
| Mimer-Misc.agda | 25 | 4.5 | λ x → Σ-i (Σ.prf x) (Σ.wit x) | 4 | 0 |  |
| Mimer-Misc.agda | 50 | 7.7 | refl | 8 | 0 |  |
| Mimer-Misc.agda | 62 | 7.3 | refl | 7 | 1 |  |
| Mimer-Misc.agda | 73 | 7.4 | refl | 8 | 0 |  |
| Mimer-Misc.agda | 76 | 6.8 | nothing | 8 | 0 |  |
| Mimer-Misc.agda | 80 | 7.1 | false | 8 | 0 |  |
| Mimer-Misc.agda | 83 | 7.1 | λ A → λ () | 8 | 0 |  |
| Auto-IndexedDatatypes.agda | 18 | 1.5 | even-0 | 1 | 0 |  |
| Auto-IndexedDatatypes.agda | 19 | 1.7 | even-s (odd-s h0) | 1 | 0 |  |
| Auto-IndexedDatatypes.agda | 29 | 1.8 | [] | 1 | 0 |  |
| Auto-IndexedDatatypes.agda | 30 | 4.6 | f x ∷ map f xs | 2 | 0 |  |
| Auto-IndexedDatatypes.agda | 64 | 4.6 | x | 1 | 0 |  |
| Auto-IndexedDatatypes.agda | 65 | 6.9 | lookup n σ | 1 | 0 |  |
| Auto-IndexedDatatypes.agda | 68 | 11.4 | eval σ e (eval σ e₁) | 1 | 0 |  |
| Auto-IndexedDatatypes.agda | 69 | 9.7 | lookup x σ | 1 | 0 |  |
| Auto-IndexedDatatypes.agda | 70 | 12.5 | eval (cons x σ) e | 1 | 0 |  |
| Auto-Modules.agda | 7 | 1.7 | λ P y → Σ-i x (y x) | 1 | 0 |  |
| Auto-Modules.agda | 12 | 9.7 | RAA (A ∨ (A → ⊥)) (λ x → x (∨-i₂ (λ y → x (∨-i₁ y)))) | 8 | 0 |  |
| Auto-Modules.agda | 17 | 5.2 | h1 A | 8 | 0 |  |
| Auto-Modules.agda | 24 | 1.8 | p px | 1 | 0 |  |

Agda's answers on the M5 Pro:

| File | Line | Agda auto |
| --- | ---: | --- |
| Mimer-BasicLogic.agda | 13 | λ A z → z |
| Mimer-BasicLogic.agda | 17 | λ A B z z₁ → z₁ z |
| Mimer-BasicLogic.agda | 21 | λ A B z → ∧-i (z ._∧_.snd) (z ._∧_.fst) |
| Mimer-BasicLogic.agda | 25 | λ A B C z → ∧-i (z ._∧_.fst ._∧_.fst) (∧-i (z ._∧_.fst ._∧_.snd) (z ._∧_.snd)) |
| Mimer-BasicLogic.agda | 30 | no solution |
| Mimer-BasicLogic.agda | 35 | no solution |
| Mimer-BasicLogic.agda | 41 | no solution |
| Mimer-BasicLogic.agda | 50 | λ () |
| Mimer-BasicLogic.agda | 54 | λ A z z₁ → z₁ z |
| Mimer-BasicLogic.agda | 58 | λ A z z₁ → z (λ z₂ → z₂ z₁) |
| Mimer-BasicLogic.agda | 63 | λ z A → z (A ∨ ¬ A) (λ z₁ → z₁ (∨-i₂ (λ z₂ → z₁ (∨-i₁ z₂)))) |
| Mimer-BasicLogic.agda | 70 | no solution |
| Mimer-BasicLogic.agda | 77 | λ z → ∧-i (λ x → z x ._∧_.fst) (λ x → z x ._∧_.snd) |
| Mimer-BasicLogic.agda | 81 | λ z x → ∧-i (z ._∧_.fst x) (z ._∧_.snd x) |
| Mimer-BasicLogic.agda | 95 | λ x → Σ-i x (record {}) |
| Mimer-BasicLogic.agda | 99 | Σ-i (λ z → z) (record {}) |
| Mimer-BasicLogic.agda | 103 | Σ-i (λ z → z) (λ x z → z) |
| Mimer-Misc.agda | 13 | λ () |
| Mimer-Misc.agda | 25 | λ z → Σ-i (z .Σ.prf) (z .Σ.wit) |
| Mimer-Misc.agda | 50 | refl |
| Mimer-Misc.agda | 62 | refl |
| Mimer-Misc.agda | 73 | refl |
| Mimer-Misc.agda | 76 | nothing |
| Mimer-Misc.agda | 80 | ♭ x |
| Mimer-Misc.agda | 83 | λ A () |
| Auto-IndexedDatatypes.agda | 18 | even-0 |
| Auto-IndexedDatatypes.agda | 19 | even-s (odd-s h0) |
| Auto-IndexedDatatypes.agda | 29 | [] |
| Auto-IndexedDatatypes.agda | 30 | f x ∷ map f xs |
| Auto-IndexedDatatypes.agda | 64 | x |
| Auto-IndexedDatatypes.agda | 65 | lookup n σ |
| Auto-IndexedDatatypes.agda | 68 | eval σ e (eval σ e₁) |
| Auto-IndexedDatatypes.agda | 69 | no solution |
| Auto-IndexedDatatypes.agda | 70 | eval (cons x σ) e |
| Auto-Modules.agda | 7 | λ P z → Σ-i x (z x) |
| Auto-Modules.agda | 12 | RAA (A ∨ ¬ A) (λ z → z (∨-i₂ (λ z₁ → z (∨-i₁ z₁)))) |
| Auto-Modules.agda | 17 | RAA (A ∨ ¬ A) (λ z → z (∨-i₂ (λ z₁ → z (∨-i₁ z₁)))) |
| Auto-Modules.agda | 24 | no solution |
