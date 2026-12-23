let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should split a constructor field identified with a captured index"
    (fun () ->
      let source last =
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
data K : Set where a b : K
data T : K → Set where
  add : ∀ {k} → T k → T k → T k
  z : ∀ {k} → T k
variable
  k : K
data Q : T k → Set where
  level : {l : T k} → Q l
  other : {l : T k} → Q l

case_of_ : ∀ {A B : Set} → A → (A → B) → B
case x of f = f x

test : (t : T k) → Q t → K
test (add l r) hyp = case hyp of λ where
  other → a
  (level {k = a}) → a
|}
        ^ last ^ "\ntest z _ = a\n"
      in
      let both = source "  (level {k = b}) → b" in
      let compute result =
        both
        ^ {|
data Eq (x : K) : K → Set where refl : Eq x x
check : Eq (test {b} (add z z) level) |}
        ^ result ^ "\ncheck = refl\n"
      in
      accepts ~bare:true (compute "b");
      rejects ~bare:true (compute "a") "!=<";
      rejects ~bare:true (source "") "incomplete pattern matching";
      rejects ~bare:true (source "  (level {k = b}) → z") "!=<");
  it "should ensure that a no-eta record needs the pattern directive" (fun () ->
      rejects
        "record R : Set where\n\
        \  no-eta-equality\n\
        \  constructor r\n\
        \  field x : ℕ\n\
         f : R → ℕ\n\
         f (r n) = n\n"
        "cannot match on the record R: it has no eta-equality and no pattern \
         directive";
      accepts
        "record R : Set where\n\
        \  no-eta-equality\n\
        \  pattern\n\
        \  constructor r\n\
        \  field x : ℕ\n\
         f : R → ℕ\n\
         f (r n) = n\n";
      let recursive directive =
        "record R : Set where\n  inductive\n" ^ directive
        ^ "  constructor r\n  field x : R\nf : R → R\nf (r n) = n\n"
      in
      rejects (recursive "") "cannot match on the record R";
      accepts (recursive "  pattern\n");
      accepts (recursive "  pattern; no-eta-equality\n");
      (* Maybe guards the recursive occurrence, so L retains eta. *)
      accepts
        "data Maybe (A : Set) : Set where\n\
        \  nothing : Maybe A\n\
        \  just : A → Maybe A\n\
         record L : Set where\n\
        \  inductive\n\
        \  constructor l\n\
        \  field\n\
        \    hd : ℕ\n\
        \    tl : Maybe L\n\
         f : L → ℕ\n\
         f (l n _) = n\n");
  it "should split another argument before a type that is still computed"
    (fun () ->
      (* [Levels n] is a pair only once the [Fin n] split makes [n] a
         successor. *)
      accepts
        {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
data Fin : ℕ → Set where
  zero : ∀ {n} → Fin (suc n)
  suc : ∀ {n} → Fin n → Fin (suc n)
Levels : ℕ → Set
Levels zero = ⊤
Levels (suc n) = Σ ℕ (λ _ → Levels n)
pick : ∀ {n} → Levels n → Fin n → ℕ
pick (l , _) zero = l
pick (_ , ls) (suc k) = pick ls k
check : pick {2} (1 , 2 , tt) (suc zero) ≡ 2
check = refl
|};
      rejects
        {|
open import Agda.Builtin.Sigma
Levels : ℕ → Set
Levels zero = ℕ
Levels (suc n) = Σ ℕ (λ _ → Levels n)
first : ∀ {n} → Levels n → ℕ
first (l , _) = l
|}
        "it is not a defined datatype");
  it "should split a proof only for a proof, unless no case is left" (fun () ->
      let prop = "{-# OPTIONS --prop #-}\n" in
      let two = "data Two : Prop where\n  one two : Two\n" in
      let rule =
        "cannot split on a datatype in Prop unless the target is in Prop"
      in
      rejects ~options:prop
        (two ^ "which : Two → Bool\nwhich one = true\nwhich two = false\n")
        rule;
      rejects ~options:prop
        (two
       ^ "which : Two → Bool\n\
          which t with t\n\
          ... | one = true\n\
          ... | two = false\n")
        rule;
      rejects ~options:prop
        (two ^ "which : Two → Bool\nwhich = λ { one → true ; two → false }\n")
        rule;
      rejects ~options:prop
        (two
       ^ "record Box : Set where\n\
         \  constructor box\n\
         \  field unbox : Two\n\
          which : Box → Bool\n\
          which (box one) = true\n\
          which (box two) = false\n")
        rule;
      rejects ~options:prop
        {|
record Acc : Prop where
  inductive
  constructor acc
  field next : ℕ → Acc

depth : Acc → ℕ
depth (acc next) = 0
|}
        rule;
      accepts ~options:prop
        {|
data Either (P Q : Prop) : Prop where
  left  : P → Either P Q
  right : Q → Either P Q

swap : {P Q : Prop} → Either (Either P Q) Q → Either Q P
swap (left (left p))  = right p
swap (left (right q)) = left q
swap (right q)        = left q

data Empty : Prop where

data _≐_ (x : ℕ) : ℕ → Prop where
  same : x ≐ x

absurd : 0 ≐ 1 → ℕ
absurd ()

record ⊤ : Prop where
  constructor tt

unit : ⊤ → ℕ
unit tt = 0
|})
