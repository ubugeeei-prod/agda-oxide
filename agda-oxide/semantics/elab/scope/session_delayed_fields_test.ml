let accepts, rejects = Source_cases.(accepts, rejects)
let options = "{-# OPTIONS --cubical --lossy-unification #-}\n"

(* The path builtin turns on the cubical rules. *)
let source =
  {|
import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- 2 ^ n steps for the result.
slow : ℕ → ℕ → ℕ
slow zero m = suc m
slow (suc n) m = slow n (slow n m)

run : ℕ → ℕ → ℕ
run k = λ n → slow (k + n) k

box : Σ (ℕ → ℕ) (λ _ → ℕ)
box = run 1 , 0
|}

let register it =
  it "should leave a function from a record unapplied in a type" (fun () ->
      accepts ~options (source ^ "p : fst box 60 ≡ 0 → ℕ\np _ = 0\n");
      accepts ~options (source ^ "p : fst box 2 ≡ 9\np = refl\n");
      rejects ~options (source ^ "p : fst box 2 ≡ 8\np = refl\n") "!=");
  it "should infer an argument through a delayed application" (fun () ->
      accepts ~options
        {|
import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
data Pair : Set where
  pair : ℕ → ℕ → Pair
make : ℕ → ℕ → Pair
make k = λ n → pair n k
box : Σ (ℕ → Pair) (λ _ → ℕ)
box = make 1 , 0
data Has : Pair → Set where
  has : (n : ℕ) → Has (pair n 1)
use : {n : ℕ} → Has (fst box n) → ℕ
use {n} _ = n
p : use (has 3) ≡ 3
p = refl
q : {a b : ℕ} → fst box a ≡ fst box b → ℕ
q {a} _ = a
r : ℕ
r = q (refl {x = pair 2 1})
|})
