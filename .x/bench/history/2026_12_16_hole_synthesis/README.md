# Hole synthesis against Agda's auto

The benchmark is every goal of Agda 2.8.0's own auto tests,
`test/interaction/{Mimer-BasicLogic,Mimer-Misc,Auto-IndexedDatatypes,Auto-Modules}.agda`
with `Auto/Prelude.agda`, copied from `.x/fixtures/git/agda` into a scratch
directory so that Agda's interface files stay out of the fixtures. Each
ag2o goal runs `Fill.run` in the bench process: one check that stops at the
goal and runs the search, then one complete check of the document per
proposal, at most 8. Agda answers `Cmd_autoOne AsIs N noRange ""` for
every goal in one `agda --interaction --no-libraries` process; its time is
that process less a process that only loads the file. Goals written
`{!-c!}` ask Agda for case splits; both tools get the same empty request.

Measured at `d28219ec6` plus the search changes of this commit (cost bound
100, 100,000 search steps, enclosing definitions cost 10 more) on an Apple
M5 Pro, pinned OxCaml and Agda 2.8.0, second of two runs:

```sh
dune build .x/bench/synthesis.exe
_build/default/.x/bench/synthesis.exe --agda "$AGDA" \
  "$DIR"/Mimer-BasicLogic.agda "$DIR"/Mimer-Misc.agda \
  "$DIR"/Auto-IndexedDatatypes.agda "$DIR"/Auto-Modules.agda
```

| Outcome | Goals |
| --- | ---: |
| Both fill | 25 |
| Only ag2o fills | 2 |
| Only Agda fills | 7 |
| Neither | 4 |
| ag2o total | 27 of 38, 3.0 s, 79 ms a goal |
| Agda total | 32 of 38, 0.67 s beyond loading (0.36 s in the first run) |

Every ag2o fill passed a complete check of the edited document; Agda's
auto gives its term without checking it again. Before the cost bound and
step budget were raised (60 and 20,000), ag2o filled 22 goals in 0.23 s.

Agda wins on deep terms: products of products (line 25), classical
lemmas through `RAA`, `f x ∷ map f xs` and `eval σ e (eval σ e₁)`, where
ag2o spends its step budget on definitions whose result is a variable.
Two goals (line 81, and the Σ swap in Mimer-Misc) used all 8 rechecks on
wrong proposals. ag2o fills two goals Agda leaves open, both with a checked
definition of the same file.

The per-goal rows:

| File | Line | ag2o ms | ag2o fill | fills | rejected | Agda auto |
| --- | ---: | ---: | --- | ---: | ---: | --- |
| Mimer-BasicLogic.agda | 13 | 76.5 | λ A x → x | 1 | 2 | λ A z → z |
| Mimer-BasicLogic.agda | 17 | 96.3 | λ A B x y → y x | 6 | 0 | λ A B z z₁ → z₁ z |
| Mimer-BasicLogic.agda | 21 | 97.4 | λ A B x → ∧-i (_∧_.snd x) (_∧_.fst x) | 3 | 3 | λ A B z → ∧-i (z ._∧_.snd) (z ._∧_.fst) |
| Mimer-BasicLogic.agda | 25 | 101.4 | none (budget) | 0 | 5 | λ A B C z → ∧-i (z ._∧_.fst ._∧_.fst) (∧-i (z ._∧_.fst ._∧_.snd) (z ._∧_.snd)) |
| Mimer-BasicLogic.agda | 30 | 103.3 | none (budget) | 0 | 0 | no solution |
| Mimer-BasicLogic.agda | 35 | 87.7 | none (budget) | 0 | 3 | no solution |
| Mimer-BasicLogic.agda | 41 | 102.4 | none (budget) | 0 | 5 | no solution |
| Mimer-BasicLogic.agda | 50 | 32.9 | λ () | 5 | 3 | λ () |
| Mimer-BasicLogic.agda | 54 | 31.8 | λ A x y → y x | 8 | 0 | λ A z z₁ → z₁ z |
| Mimer-BasicLogic.agda | 58 | 23.0 | λ A x y → x (λ z → z y) | 8 | 0 | λ A z z₁ → z (λ z₂ → z₂ z₁) |
| Mimer-BasicLogic.agda | 63 | 65.0 | none (budget) | 0 | 1 | λ z A → z (A ∨ ¬ A) (λ z₁ → z₁ (∨-i₂ (λ z₂ → z₁ (∨-i₁ z₂)))) |
| Mimer-BasicLogic.agda | 70 | 92.3 | none (budget) | 0 | 1 | no solution |
| Mimer-BasicLogic.agda | 77 | 104.4 | λ x → ∧-i (λ y → _∧_.fst (x y)) (λ y → _∧_.snd (x y)) | 1 | 1 | λ z → ∧-i (λ x → z x ._∧_.fst) (λ x → z x ._∧_.snd) |
| Mimer-BasicLogic.agda | 81 | 103.5 | none | 0 | 8 | λ z x → ∧-i (z ._∧_.fst x) (z ._∧_.snd x) |
| Mimer-BasicLogic.agda | 95 | 83.7 | λ x → Σ-i x record { } | 3 | 4 | λ x → Σ-i x (record {}) |
| Mimer-BasicLogic.agda | 99 | 19.4 | h14 (λ x → x) | 3 | 5 | Σ-i (λ z → z) (record {}) |
| Mimer-BasicLogic.agda | 103 | 18.1 | Σ-i (λ x → x) (λ x y → y) | 1 | 7 | Σ-i (λ z → z) (λ x z → z) |
| Mimer-Misc.agda | 13 | 15.7 | λ () | 4 | 4 | λ () |
| Mimer-Misc.agda | 25 | 16.6 | none | 0 | 8 | λ z → Σ-i (z .Σ.prf) (z .Σ.wit) |
| Mimer-Misc.agda | 50 | 19.7 | refl | 3 | 5 | refl |
| Mimer-Misc.agda | 62 | 20.1 | refl | 5 | 3 | refl |
| Mimer-Misc.agda | 73 | 23.2 | refl | 5 | 3 | refl |
| Mimer-Misc.agda | 76 | 24.8 | nothing | 7 | 1 | nothing |
| Mimer-Misc.agda | 80 | 19.5 | false | 5 | 3 | ♭ x |
| Mimer-Misc.agda | 83 | 39.7 | λ A → λ () | 8 | 0 | λ A () |
| Auto-IndexedDatatypes.agda | 18 | 72.5 | even-0 | 1 | 1 | even-0 |
| Auto-IndexedDatatypes.agda | 19 | 91.2 | even-s (odd-s h0) | 1 | 1 | even-s (odd-s h0) |
| Auto-IndexedDatatypes.agda | 29 | 111.3 | [] | 1 | 0 | [] |
| Auto-IndexedDatatypes.agda | 30 | 126.0 | none (budget) | 0 | 0 | f x ∷ map f xs |
| Auto-IndexedDatatypes.agda | 64 | 135.0 | x | 1 | 2 | x |
| Auto-IndexedDatatypes.agda | 65 | 178.2 | lookup n σ | 1 | 0 | lookup n σ |
| Auto-IndexedDatatypes.agda | 68 | 195.3 | none (budget) | 0 | 1 | eval σ e (eval σ e₁) |
| Auto-IndexedDatatypes.agda | 69 | 127.6 | lookup x σ | 1 | 1 | no solution |
| Auto-IndexedDatatypes.agda | 70 | 148.9 | eval (cons x σ) e | 1 | 0 | eval (cons x σ) e |
| Auto-Modules.agda | 7 | 107.0 | λ P y → Σ-i x (y x) | 1 | 1 | λ P z → Σ-i x (z x) |
| Auto-Modules.agda | 12 | 71.7 | none (budget) | 0 | 1 | RAA (A ∨ ¬ A) (λ z → z (∨-i₂ (λ z₁ → z (∨-i₁ z₁)))) |
| Auto-Modules.agda | 17 | 84.9 | h1 A | 1 | 1 | RAA (A ∨ ¬ A) (λ z → z (∨-i₂ (λ z₁ → z (∨-i₁ z₁)))) |
| Auto-Modules.agda | 24 | 141.2 | p px | 1 | 1 | no solution |
