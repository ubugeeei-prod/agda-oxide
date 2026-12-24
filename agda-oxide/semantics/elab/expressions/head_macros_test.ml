let accepts, rejects = Source_cases.(accepts, rejects)

let shared =
  {|open import Agda.Builtin.Reflection using (Term; TC; unify; con; bindTC)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.List using ([])
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
macro
  solve : Term → TC ⊤
  solve hole = unify hole (con (quote refl) [])
cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl
|}

(* A proof macro that waits until both ends of its goal are known. *)
let waiting_macro =
  {|open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (Nat; suc; _+_)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Unit using (⊤)
same : {A : Set} {x : A} → x ≡ x
same {x = x} i = x
fill : Term → Term → TC ⊤
fill hole (def _ (_ ∷ _ ∷ arg _ (meta m _) ∷ _)) = blockOnMeta m
fill hole (def _ (_ ∷ _ ∷ _ ∷ arg _ (meta m _) ∷ [])) = blockOnMeta m
fill hole (def _ (_ ∷ _ ∷ _ ∷ _ ∷ [])) = unify hole (def (quote same) [])
fill hole (meta m _) = blockOnMeta m
fill hole goal = typeError (termErr goal ∷ [])
macro
  solve : Nat → Term → TC ⊤
  solve _ hole =
    bindTC (inferType hole) (λ goal → bindTC (normalise goal) (fill hole))
|}

let cubical = "{-# OPTIONS --safe --cubical #-}\n"

let register it =
  it "should run a proof macro as the operand of a map" (fun () ->
      accepts ~bare:true
        (shared ^ "test : (n : Nat) → suc n ≡ suc n\ntest n = cong suc solve\n"));
  it "should refuse a proof that the operand's goal does not admit" (fun () ->
      rejects ~bare:true
        (shared
       ^ "test : (m n : Nat) → suc m ≡ suc n\ntest m n = cong suc solve\n")
        "m !=< m ≡ n");
  it "should check a local proof after the use that determines its goal"
    (fun () ->
      let source right body =
        waiting_macro
        ^ Printf.sprintf
            {|
data Box (A : Set) (R : A → A → Set) : Set where
  [_] : A → Box A R
cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f p i = f (p i)
module _ (P : Nat → Set) where
  Rel : Σ Nat P → Σ Nat P → Set
  Rel x y = fst x ≡ fst y
  both : {x y : Σ Nat P} → fst x ≡ fst y → x ≡ y → x ≡ y
  both _ p = p
  test : (n : Nat) (p : P n) → [_] {R = Rel} (n , p) ≡ [ n , p ]
  test n p = %s
    where
    path : [ n , p ] ≡ [ %s , p ]
    path = cong [_] (both (solve 0) same)
|}
            body right
      in
      accepts ~bare:true ~options:cubical (source "n" "path");
      rejects ~bare:true ~options:cubical (source "suc n" "path") "!=<";
      rejects ~bare:true ~options:cubical (source "n" "same")
        "unsolved metavariable");
  it "should compare a path constructor with its goal before a proof inside it"
    (fun () ->
      let source left right =
        waiting_macro
        ^ Printf.sprintf
            {|
data Quotient (A : Set) (R : A → A → Set) : Set where
  [_] : A → Quotient A R
  equal : (a b : A) → R a b → [ a ] ≡ [ b ]
Pair : Set
Pair = Σ Nat (λ _ → Nat)
Rel : Pair → Pair → Set
Rel x y = Σ Nat (λ u → u + fst x ≡ u + fst y)
test : (n m : Nat) → [_] {R = Rel} (n , m) ≡ [ %s , 0 ]
test n m = equal %s _ (0 , solve 0)
|}
            right left
      in
      accepts ~bare:true ~options:cubical (source "_" "n");
      accepts ~bare:true ~options:cubical (source "(n , m)" "n");
      rejects ~bare:true ~options:cubical (source "_" "suc n") "!=<")
