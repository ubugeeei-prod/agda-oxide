let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should omit only irrelevant fields from constructor equations" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let data = "data R : Set where\n  mk : ℕ → .ℕ → R\n" in
      accepts ~options
        (data
       ^ {|
inj : {x y a b : ℕ} → mk x a ≡ mk y b → x ≡ y
inj refl = refl
|});
      rejects ~options
        (data
       ^ {|
bad : {x y a b : ℕ} → mk x a ≡ mk y b → a ≡ b
bad refl = refl
|})
        "a ≡ a !=< a ≡ b";
      rejects ~options
        (data
       ^ {|
bad : {x a b : ℕ} → (p : mk x a ≡ mk x b) → p ≡ refl
bad refl = refl
|}
        )
        "cannot eliminate the reflexive equation x = x without K");
  it "should keep the index and payload positions across an irrelevant field"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let data = {|
data R : ℕ → Set where
  mk : (n x : ℕ) → .ℕ → R n
|} in
      accepts ~options
        (data
       ^ {|
inj : {n x y a b : ℕ} → mk n x a ≡ mk n y b → x ≡ y
inj refl = refl
|}
        );
      rejects ~options
        (data
       ^ {|
bad : {n x a b : ℕ} (e : mk n x a ≡ mk n x b) → e ≡ refl
bad refl = refl
|}
        )
        "cannot eliminate the reflexive equation x = x without K");
  it "should keep constructor witnesses unavailable to relevant code" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let data = "data R : Set where\n  mk : ℕ → .ℕ → R\nbad : R → ℕ\n" in
      rejects ~options
        (data ^ "bad (mk x a) = a\n")
        "a is irrelevant, so it cannot be used in a relevant position";
      rejects ~options
        (data ^ "bad (mk x zero) = zero\nbad (mk x (suc a)) = zero\n")
        "cannot match on");
  it "should infer irrelevant witnesses from a constructor pattern" (fun () ->
      accepts ~options:"{-# OPTIONS --safe --without-K #-}\n"
        {|
record R : Set where
  no-eta-equality
  pattern
  constructor mk
  field
    n : ℕ
    .p : ℕ

cong : ∀ {x y} .{a b : ℕ} → x ≡ y → mk x a ≡ mk y b
cong refl = refl

test : (r s : R) → R.n r ≡ R.n s → r ≡ s
test (mk x _) (mk y _) = cong
|});
  it
    "should contract projected index functions over exactly their fresh \
     arguments" (fun () ->
      let source ?(eta = "") ?(other = "λ x y → op (inner b) x y")
          ?(goal = "p ≡ pair (op (inner b)) (tag p)") arguments =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
record Pair : Set where
%s  constructor pair
  field op : Nat → Nat → Nat
        tag : Nat
record Bundle : Set where
  constructor pack
  field inner : Pair
open Pair using (op; tag)
open Bundle using (inner)
test : (b : Bundle) (p : Pair) →
       (λ x y → op p %s) ≡ (%s) → %s
test b p refl = refl
|}
          eta arguments other goal
      in
      accepts ~bare:true (source "x y");
      let stuck = "cannot decide whether the constructor refl applies" in
      List.iter
        (fun args -> rejects ~bare:true (source args) stuck)
        [ "y x"; "x x" ];
      rejects ~bare:true (source ~eta:"  no-eta-equality\n" "x y") stuck;
      rejects ~bare:true
        (source ~goal:"p ≡ pair (op (inner b)) (suc (tag p))" "x y")
        "!=<";
      rejects ~bare:true
        (source ~other:"op p" ~goal:"p ≡ p" "x y")
        "cannot eliminate the reflexive equation")
