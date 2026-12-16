# Hole synthesis: recursion, settled equations and local projections

The same benchmark as [hole synthesis](../2026_12_16_hole_synthesis/README.md):
every goal of Agda 2.8.0's auto tests
`test/interaction/{Mimer-BasicLogic,Mimer-Misc,Auto-IndexedDatatypes,Auto-Modules}.agda`
with `Auto/Prelude.agda`, copied into a scratch directory. Each ag2o goal
runs `Fill.run` in the bench process (one check that stops at the goal and
searches, then at most 8 complete checks of the edited document); Agda
answers `Cmd_autoOne` in one `agda --interaction` process, timed less a
process that only loads the file.

Measured at `95d1eae98` plus the commit that records this, on an Apple M5
Pro under a load average of about 10, pinned OxCaml and Agda 2.8.0:

```sh
dune build .x/bench/synthesis.exe
_build/default/.x/bench/synthesis.exe --agda "$AGDA" \
  "$DIR"/Mimer-BasicLogic.agda "$DIR"/Mimer-Misc.agda \
  "$DIR"/Auto-IndexedDatatypes.agda "$DIR"/Auto-Modules.agda
```

| Change | ag2o goals | rejected proposals | ag2o time |
| --- | ---: | ---: | ---: |
| Before (record above) | 27 of 38 | 85 | 3.0–3.5 s, 79–91 ms a goal |
| Recursive calls only with a smaller variable | 27 | 28 | 2.95 s |
| Postponed equations retried, unsettled proposals last | 28 | 2 | 2.55 s |
| Projections of locals only, context variables keyed | 31 | 1 | 0.21–0.40 s, 5.5–11 ms a goal |

Agda's auto filled 32 goals in 0.20 s and 0.42 s beyond loading in two
runs. Every ag2o fill passed a complete check of the edited document.

Outcomes against Agda after the last change:

| Outcome | Goals |
| --- | ---: |
| Both fill | 28 |
| Only ag2o fills | 3 |
| Only Agda fills | 4 |
| Neither | 3 |

ag2o now fills the nested pair (line 25), `h13` (line 81), the Σ swap and
`map`'s cons clause (as `_∷_ (f x) (map (λ y → f x) xs)`, which checks but
is not Agda's `f x ∷ map f xs`). No search ran out of steps: the four
goals only Agda fills (`h10`, `eval σ e (eval σ e₁)`, two `RAA` terms)
are outside the components or the cost bound, and the three goals
neither fills ask for case splits.

The per-goal rows of the second run:

| File | Line | ag2o ms | ag2o fill | fills | rejected | Agda auto |
| --- | ---: | ---: | --- | ---: | ---: | --- |
| Mimer-BasicLogic.agda | 13 | 10.7 | λ A x → x | 1 | 0 | λ A z → z |
| Mimer-BasicLogic.agda | 17 | 17.1 | λ A B x y → y x | 6 | 0 | λ A B z z₁ → z₁ z |
| Mimer-BasicLogic.agda | 21 | 15.0 | λ A B x → ∧-i (_∧_.snd x) (_∧_.fst x) | 8 | 0 | λ A B z → ∧-i (z ._∧_.snd) (z ._∧_.fst) |
| Mimer-BasicLogic.agda | 25 | 9.6 | λ A B C x → ∧-i (_∧_.fst (_∧_.fst x)) (∧-i (_∧_.snd (_∧_.fst x)) (_∧_.snd x)) | 3 | 0 | λ A B C z → ∧-i (z ._∧_.fst ._∧_.fst) (∧-i (z ._∧_.fst ._∧_.snd) (z ._∧_.snd)) |
| Mimer-BasicLogic.agda | 30 | 2.9 | none | 0 | 0 | no solution |
| Mimer-BasicLogic.agda | 35 | 2.3 | none | 0 | 0 | no solution |
| Mimer-BasicLogic.agda | 41 | 5.6 | none | 0 | 0 | no solution |
| Mimer-BasicLogic.agda | 50 | 13.7 | λ () | 8 | 0 | λ () |
| Mimer-BasicLogic.agda | 54 | 13.7 | λ A x y → y x | 8 | 0 | λ A z z₁ → z₁ z |
| Mimer-BasicLogic.agda | 58 | 24.3 | λ A x y → x (λ z → z y) | 8 | 0 | λ A z z₁ → z (λ z₂ → z₂ z₁) |
| Mimer-BasicLogic.agda | 63 | 14.2 | none | 0 | 0 | λ z A → z (A ∨ ¬ A) (λ z₁ → z₁ (∨-i₂ (λ z₂ → z₁ (∨-i₁ z₂)))) |
| Mimer-BasicLogic.agda | 70 | 4.2 | none | 0 | 0 | no solution |
| Mimer-BasicLogic.agda | 77 | 6.0 | λ x → ∧-i (λ y → _∧_.fst (x y)) (λ y → _∧_.snd (x y)) | 1 | 0 | λ z → ∧-i (λ x → z x ._∧_.fst) (λ x → z x ._∧_.snd) |
| Mimer-BasicLogic.agda | 81 | 7.4 | λ x y → ∧-i (_∧_.fst x y) (_∧_.snd x y) | 1 | 0 | λ z x → ∧-i (z ._∧_.fst x) (z ._∧_.snd x) |
| Mimer-BasicLogic.agda | 95 | 10.5 | λ x → Σ-i x record { } | 3 | 0 | λ x → Σ-i x (record {}) |
| Mimer-BasicLogic.agda | 99 | 14.3 | h14 (λ x → x) | 4 | 0 | Σ-i (λ z → z) (record {}) |
| Mimer-BasicLogic.agda | 103 | 5.4 | Σ-i (λ x → x) (λ x y → y) | 1 | 0 | Σ-i (λ z → z) (λ x z → z) |
| Mimer-Misc.agda | 13 | 24.4 | λ () | 8 | 0 | λ () |
| Mimer-Misc.agda | 25 | 11.1 | λ x → Σ-i (Σ.prf x) (Σ.wit x) | 4 | 0 | λ z → Σ-i (z .Σ.prf) (z .Σ.wit) |
| Mimer-Misc.agda | 50 | 19.3 | refl | 8 | 0 | refl |
| Mimer-Misc.agda | 62 | 15.8 | refl | 7 | 1 | refl |
| Mimer-Misc.agda | 73 | 20.7 | refl | 8 | 0 | refl |
| Mimer-Misc.agda | 76 | 14.9 | nothing | 8 | 0 | nothing |
| Mimer-Misc.agda | 80 | 20.5 | false | 8 | 0 | ♭ x |
| Mimer-Misc.agda | 83 | 19.6 | λ A → λ () | 8 | 0 | λ A () |
| Auto-IndexedDatatypes.agda | 18 | 4.9 | even-0 | 1 | 0 | even-0 |
| Auto-IndexedDatatypes.agda | 19 | 5.0 | even-s (odd-s h0) | 1 | 0 | even-s (odd-s h0) |
| Auto-IndexedDatatypes.agda | 29 | 3.9 | [] | 1 | 0 | [] |
| Auto-IndexedDatatypes.agda | 30 | 5.6 | _∷_ (f x) (map (λ y → f x) xs) | 1 | 0 | f x ∷ map f xs |
| Auto-IndexedDatatypes.agda | 64 | 6.7 | x | 1 | 0 | x |
| Auto-IndexedDatatypes.agda | 65 | 7.4 | lookup n σ | 1 | 0 | lookup n σ |
| Auto-IndexedDatatypes.agda | 68 | 5.8 | none | 0 | 0 | eval σ e (eval σ e₁) |
| Auto-IndexedDatatypes.agda | 69 | 7.5 | lookup x σ | 1 | 0 | no solution |
| Auto-IndexedDatatypes.agda | 70 | 9.1 | eval (cons x σ) e | 1 | 0 | eval (cons x σ) e |
| Auto-Modules.agda | 7 | 4.2 | λ P y → Σ-i x (y x) | 1 | 0 | λ P z → Σ-i x (z x) |
| Auto-Modules.agda | 12 | 6.7 | none | 0 | 0 | RAA (A ∨ ¬ A) (λ z → z (∨-i₂ (λ z₁ → z (∨-i₁ z₁)))) |
| Auto-Modules.agda | 17 | 8.7 | h1 A | 1 | 0 | RAA (A ∨ ¬ A) (λ z → z (∨-i₂ (λ z₁ → z (∨-i₁ z₁)))) |
| Auto-Modules.agda | 24 | 3.3 | p px | 1 | 0 | no solution |
