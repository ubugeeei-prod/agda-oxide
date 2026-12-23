let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should wait with backtracking for a class argument not yet known"
    (fun () ->
      accepts ~options:"{-# OPTIONS --backtracking-instance-search #-}\n"
        {|
record C (A : Set) : Set where
  field c : A → ℕ
open C {{...}}

instance
  cList : {A : Set} {{_ : C A}} → C (List A)
  cList = record { c = λ _ → 1 }

record S : Set₁ where
  field
    Carrier : Set
    {{eqC}} : C Carrier
open S

variable
  s : S

postulate
  q : (z : Carrier s) → c z ≡ c z

record Ix (n : ℕ) : Set where
  field ix : ℕ
open Ix {{...}}

instance
  ixSuc : {n : ℕ} → Ix (suc n)
  ixSuc = record { ix = 1 }

r : (n : ℕ) → ℕ
r n = ix {n = suc n}

t : {X : Set} {{_ : C X}} → X → ℕ
t x = c x
|});
  it "should solve a parent result before the component tactic reads its type"
    (fun () ->
      let source carrier =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Sigma
inspect : Set → Term → TC ⊤
inspect A hole = bindTC (bindTC (quoteTC A) reduce) λ where
  (def (quote Bool) []) → bindTC (quoteTC tt) (unify hole)
  (meta m _) → blockOnMeta m
  _ → typeError (strErr "expected Bool" ∷ [])
record Class (A : Set) : Set where
  constructor witness
  field value : ⊤
instance
  derive : {A : Set} → {@(tactic inspect A) x : ⊤} → Class A
  derive {x = x} = witness x
  {-# OVERLAPS derive #-}
  pair : {A : Set} {B : A → Set} → ⦃ Class A ⦄ → Class (Σ A B)
  pair = witness tt
  {-# OVERLAPPABLE pair #-}
record Flag : Set where
  constructor flag
  field bit : Bool
open Flag ⦃ ... ⦄
instance
  yes : Flag
  yes = flag true
family : Bool → Set → Set
family true A = A → A
family false A = Bool
postulate use : {A : Set} (b : Bool) → ⦃ Class A ⦄ → family b A
P = Σ |}
        ^ carrier ^ {| (λ _ → Bool)
goal : P → P
goal = use bit
|}
      in
      accepts ~bare:true (source "Bool");
      rejects ~bare:true (source "⊤") "expected Bool")
