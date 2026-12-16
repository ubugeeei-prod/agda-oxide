let accepts, rejects, cubical, interval, standing_in =
  Elab_check_support_test.(accepts, rejects, cubical, interval, standing_in)

let register it =
  it "should infer an interval domain from the first face restriction"
    (fun () ->
      let family =
        interval
        ^ "open import Agda.Builtin.Cubical.Sub using () renaming (Sub to \
           _[_↦_])\n\
           F : SSet\n\
           F = ∀ i → Bool [ _ ↦ (λ { (i = i0) → true"
      in
      accepts ~options:cubical (family ^ " ; (i = i1) → false }) ]\n");
      rejects ~options:cubical
        (family ^ " ; (i = i0) → false }) ]\n")
        "true != false");
  it "should recover a projected carrier before comparing path endpoints"
    (fun () ->
      let source directive =
        {|
open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Primitive.Cubical using (I; i0; i1)
open import Agda.Builtin.Cubical.Path using (PathP) renaming (_≡_ to _≈_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Unit using (⊤; tt)

same : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≈ x
same {x = x} i = x

pointwise : ∀ {ℓ ℓ'} {A : Set ℓ} {B : A → I → Set ℓ'}
  {f : (x : A) → B x i0} {g : (x : A) → B x i1}
  → ((x : A) → PathP (B x) (f x) (g x))
  → PathP (λ i → (x : A) → B x i) f g
pointwise p i x = p x i

record Unit {ℓ : Level} : Set ℓ where
|}
        ^ directive
        ^ {|  field top : ⊤

Object : (ℓ : Level) → Set (lsuc ℓ)
Object ℓ = Σ (Set ℓ) (λ _ → ⊤)

Hom : ∀ {ℓ ℓ'} → Object ℓ → Object ℓ' → Set (ℓ ⊔ ℓ')
Hom A B = Σ (fst A → fst B) (λ _ → ⊤)

ext : ∀ {ℓ ℓ'} {A : Object ℓ} {B : Object ℓ'} {f g : Hom A B}
  → fst f ≈ fst g → f ≈ g
ext p i = p i , tt

unique : ∀ {ℓ ℓ'} (A : Object ℓ') (f g : Hom A (Unit {ℓ} , tt)) → f ≈ g
unique A f g = ext (pointwise λ _ → same)
|}
      in
      accepts ~options:cubical (source "");
      rejects ~options:cubical (source "  no-eta-equality\n") "!=<");
  it "should compare paths at the type of their interior points" (fun () ->
      let paths fields =
        interval
        ^ {|
open import Agda.Builtin.Unit
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
same : {A : Set} {x : A} → x ≡p x
same {x = x} i = x
record R : Set where
|}
        ^ fields
        ^ {|
test : (x y : R) (p q : x ≡p y) → p ≡p q
test x y p q = same
|}
      in
      accepts ~options:cubical (paths "  field value : ⊤");
      rejects ~options:cubical (paths "  field value : ℕ") "!=<";
      rejects ~options:cubical
        (paths "  no-eta-equality\n  field value : ⊤")
        "!=<");
  it "should prune a neutral path but retain a matchable constructor" (fun () ->
      let path =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n"
      in
      accepts ~options:cubical
        (path
       ^ {|
data E : Set where
prop : (x y : E) → x ≡p y
prop ()
elim : {P : E → Set} (x : E) → P x
elim ()
direct : {A : Set} (x y : E) (p : x ≡p y) (i : I) → A
direct x y p i = elim (p i)
blocked : {A : Set} (x y : E) (i : I) → A
blocked x y i = elim (prop x y i)
record R : Set where
  no-eta-equality
  field key : E
projected : {A : Set} (x y : R) (p : x ≡p y) (i : I) → A
projected x y p i = elim (R.key (p i))
|}
        );
      rejects ~options:cubical
        (path
       ^ {|
data T : Set where
  up : T
  squash : (x y : T) → x ≡p y
postulate elim : {P : T → Set} (x : T) → P x
test : {A : Set} (x y : T) (i : I) → A
test x y i = elim (squash x y i)
|}
        )
        "unsolved metavariable");
  it "should retry a path occurrence after a later argument fixes it" (fun () ->
      let source body =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
same : {A : Set} {x : A} → x ≡p x
same {x = x} i = x
postulate
  choose : {A : Set} {x : A} → (f : A → A) → f x ≡p x → (z : A) → z ≡p x → A
eta : {A : Set} {x y : A} → x ≡p y → x ≡p y → x ≡p y
eta q p i = |}
        ^ body
        ^ {|
test : {A : Set} {x y : A} → x ≡p y → x ≡p y → x ≡p y
test q p = choose (eta q) same p same
|}
      in
      accepts ~options:cubical (source "p i");
      rejects ~options:cubical (source "q i") "!=<");
  it "should infer a constructor over a reversed abstract path" (fun () ->
      let source proof =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data Fin : Nat → Set where
  zero : {n : Nat} → Fin (suc n)
  suc : {n : Nat} → Fin n → Fin (suc n)
module Hidden where
  abstract
    keep : {x y : Nat} → x ≡ y → x ≡ y
    keep p = p
rev : {x y : Nat} → x ≡ y → y ≡ x
rev p i = p (primINeg i)
cong : {A : Set} {B : A → Set} {x y : A} (f : (a : A) → B a) (p : x ≡ y) →
       PathP (λ i → B (p i)) (f x) (f y)
cong f p i = f (p i)
test : (x y : Nat) → x ≡ y → suc y ≡ suc x
test x y p = cong suc |}
        ^ proof ^ "\n"
      in
      Source_cases.accepts ~bare:true ~options:cubical
        (source "(rev (Hidden.keep p))");
      Source_cases.rejects ~bare:true ~options:cubical
        (source "(Hidden.keep p)") "!=<");
  it "should infer an overloaded successor over a recursive path" (fun () ->
      let congruence =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
data Fin : ℕ → Set where
  zero : {n : ℕ} → Fin (suc n)
  suc : {n : ℕ} → Fin n → Fin (suc n)
cong : {A : Set} {B : A → Set} {x y : A} (f : (a : A) → B a) (p : x ≡p y) →
       PathP (λ i → B (p i)) (f x) (f y)
cong f p i = f (p i)
same : (n : ℕ) → n ≡p n
same zero i = 0
same (suc n) = cong suc |}
      in
      accepts ~options:cubical (congruence ^ "(same n)\n");
      rejects ~options:cubical (congruence ^ "(same (suc n))\n") "!=<");
  it "should infer an overloaded successor after projecting a recursive path"
    (fun () ->
      let source call =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data Fin : Nat → Set where
  zero : {n : Nat} → Fin (suc n)
  suc : {n : Nat} → Fin n → Fin (suc n)
record Cell : Set where
  constructor cell
  field val : Nat
open Cell
cong : {A : Set} {B : A → Set} {x y : A} (f : (a : A) → B a) (p : x ≡ y) →
       PathP (λ i → B (p i)) (f x) (f y)
cong f p i = f (p i)
lift : {x y : Cell} → val x ≡ val y → x ≡ y
lift p i = cell (p i)
same : (n : Nat) → cell n ≡ cell n
same zero i = cell 0
same (suc n) = lift (cong suc (cong val |}
        ^ call ^ "))\n"
      in
      Source_cases.accepts ~bare:true ~options:cubical (source "(same n)");
      Source_cases.rejects ~bare:true ~options:cubical (source "(same (suc n))")
        "!=<");
  it "should compare nested path applications under eta" (fun () ->
      let square point =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
flat : (n : ℕ) → n ≡p n
flat n i = n
test : (n : ℕ) (p : flat n ≡p flat n) (i : I) → p i ≡p p i
test n p i k j = p i |}
        ^ point ^ "\n"
      in
      accepts ~options:cubical (square "j");
      rejects ~options:cubical (square "(~ j)") "at the endpoint i0");
  it "should compare partial functions on the intersection of their faces"
    (fun () ->
      let system right =
        interval
        ^ {|
identity : ℕ → ℕ
identity n = n
test : (i j : I) → Partial (i ∨ j) (ℕ → ℕ)
test i j (i = i1) = primTransp (λ _ → ℕ) i0
test i j (j = i1) = |}
        ^ right ^ "\n"
      in
      accepts ~options:cubical (system "identity");
      rejects ~options:cubical (system "suc") "!= suc");
  it "should check a partial union before reducing either endpoint" (fun () ->
      let clash faces result =
        rejects ~options:cubical
          (interval
          ^ Printf.sprintf
              {|bad : (i j : I) → primPOr %s {A = λ _ → ℕ} (λ _ → 0) (λ _ → 1) 1=1 ≡ %s
bad i j = refl
|}
              faces result)
          "0 !=< 1 on the overlap"
      in
      clash "i1 j" "0";
      clash "i i1" "1";
      rejects ~options:cubical
        (interval
       ^ {|bad : (i j : I) → Partial i ℕ → Partial j ℕ → Partial (i ∨ j) ℕ
bad i j = primPOr i j {A = λ _ → ℕ}
|}
        )
        "primPOr must be fully applied");
  it "should check systems against partial element types" (fun () ->
      accepts ~options:cubical
        (interval
       ^ "ends : (i : I) → Partial (i ∨ ~ i) Bool\n\
          ends i (i = i0) = true\n\
          ends i (i = i1) = false\n\
          ends′ : (i : I) → Partial (i ∨ ~ i) Bool\n\
          ends′ i = λ where\n\
         \  (i = i0) → true\n\
         \  (i = i1) → false\n\
          overlapping : (i j : I) → Partial (~ i ∨ i ∨ (i ∧ j)) Bool\n\
          overlapping i j = λ where\n\
         \  (i = i1) → true\n\
         \  (i = i1) (j = i1) → true\n\
         \  (i = i0) → false\n\
          nowhere : {A : Set} → Partial i0 A\n\
          nowhere = λ ()\n\
          at0 : ends i0 1=1 ≡ true\n\
          at0 = refl\n\
          at1 : ends′ i1 1=1 ≡ false\n\
          at1 = refl\n\
          union : primPOr i0 i1 {A = λ _ → ℕ} (λ _ → 0) (λ _ → 1) 1=1 ≡ 1\n\
          union = refl\n\
          union′ : (i j : I) → primPOr i1 j {A = λ _ → ℕ} (λ _ → 0) (λ _ → 0) \
          1=1 ≡ 0\n\
          union′ i j = refl\n\
          right : (i : I) → primPOr i i1 {A = λ _ → ℕ} (λ _ → 1) (λ _ → 1) 1=1 \
          ≡ 1\n\
          right i = refl\n\
          left : (i : I) (o : IsOne i) →\n\
         \  primPOr i i0 {A = λ _ → ℕ} (λ _ → 0) (λ _ → 1) o ≡ 0\n\
          left i o = refl\n");
      (* A clause is checked where its face holds: [a : A i0] has type [A i]
         there. *)
      accepts ~options:cubical
        (interval
       ^ "start : (A : I → Set) (a : A i0) (i : I) → Partial (~ i) (A i)\n\
          start A a i (i = i0) = a\n");
      rejects ~options:cubical
        (interval
       ^ "clash : (i j : I) → Partial (i ∨ (i ∧ j)) Bool\n\
          clash i j = λ where\n\
         \  (i = i1) → true\n\
         \  (i = i1) (j = i1) → false\n")
        "true != false of type Bool";
      rejects ~options:cubical
        (interval
       ^ "half : (i : I) → Partial (i ∨ ~ i) Bool\nhalf i (i = i0) = true\n")
        "!= primINeg i of type I";
      (* The interval is a De Morgan algebra, not a Boolean one. *)
      rejects ~options:cubical
        (interval
       ^ "whole : (i : I) → Partial i1 Bool\n\
          whole i (i = i0) = true\n\
          whole i (i = i1) = false\n")
        "of type I";
      accepts ~options:cubical
        (interval
       ^ "both : (i j : I) → Partial (i ∧ j) Bool\n\
          both i j = λ where ((i ∧ j) = i1) → true\n\
          corner : (i j : I) → Partial (~ i ∧ j) Bool\n\
          corner i j = λ where ((i ∨ ~ j) = i0) → true\n");
      rejects ~options:cubical
        (interval
       ^ "bad : (i j : I) → Partial (i ∧ j) Bool\n\
          bad i j = λ where ((i ∨ j) = i1) → true\n")
        "not a single conjunction";
      rejects ~options:cubical
        (interval
       ^ "bad : (i j : I) → Partial j Bool\n\
          bad i j = λ where ((i ∨ ~ j) = i0) → true\n")
        "of type I";
      rejects ~options:cubical
        (interval
       ^ "bad : (i j : I) → Partial i Bool\n\
          bad i j = λ { ((i ∧ j) = i1) → true ; (i = i1) → false }\n")
        "true != false of type Bool";
      rejects ~options:cubical
        (interval
       ^ "bad : (i j : I) → Partial i Bool\nbad i j = λ where (i = j) → true\n"
        )
        "endpoint is not i0 or i1";
      rejects ~options:cubical
        (interval
       ^ "bad : (i : I) → Partial i0 Bool\n\
          bad i = λ where (i = i0) (i = i1) → true\n")
        "contradict each other";
      rejects ~options:cubical
        (interval
       ^ "bad : (b : Bool) (i : I) → Partial i Bool\n\
          bad b i = λ where (b = i1) → true\n")
        "b is not of type I";
      rejects ~options:cubical
        (interval
       ^ "postulate use : {φ : I} → Partial φ Bool → Bool\n\
          bad : (i : I) → Partial (~ i) Bool\n\
          bad i = λ where (i = i0) → use (λ where (i = i1) → true)\n")
        "a variable that already has a value";
      rejects ~options:cubical
        (interval ^ "bad : (i : I) → Bool\nbad i = λ where (i = i1) → true\n")
        "a system needs a partial element type, not Bool";
      rejects ~options:cubical
        (interval
       ^ "bad : (i : I) → ℕ → Bool\nbad i = λ where (i = i1) → true\n")
        "a system needs a partial element type";
      (* An irrelevant domain is not IsOne either; Agda 2.8.0 reports that
         splitting on partial elements needs the type Partial. *)
      rejects ~options:cubical
        (interval
       ^ "bad : (i : I) → .ℕ → Bool\nbad i = λ where (i = i1) → true\n")
        "a system needs a partial element type";
      rejects ~options:cubical
        (interval
       ^ "bad : (i : I) → Partial i Bool\nbad i = λ where (x = i1) → true\n")
        "not in scope: x");
  rejects ~options:cubical "bad : Set → Set\nbad = λ where (x = y) → x\n"
    "unsupported: cubical face constraints";
  (* Clauses with auxiliary declarations are not read as a system. *)
  rejects ~options:cubical
    (interval
   ^ "bad : (i : I) → Partial i Bool\nbad i (i = i1) = b\n  where b = true\n")
    "unsupported: cubical face constraints";
  (* Clauses with different patterns make separate systems. *)
  rejects ~options:cubical
    (interval
   ^ "bad : (i : I) → Partial (i ∨ ~ i) Bool\n\
      bad i (i = i0) = true\n\
      bad j (j = i1) = false\n")
    "of type I";
  accepts ~options:cubical
    (interval ^ "nowhere : {A : Set} → Partial i0 A\nnowhere ()\n");
  rejects ~options:cubical
    (interval ^ "bad : (i : I) → Partial i Bool\nbad i ()\n")
    "IsOne i: it is not a defined datatype";
  it "should infer a path from its line only when both endpoints agree"
    (fun () ->
      let example boundary =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n\
           postulate\n\
          \  F : (I → Set) → Set\n\
          \  pick : {X Y : Set} {P : X ≡p " ^ boundary
        ^ "} → F (λ i → P i) → X ≡p Y\n\
           infer : (X Y : Set) (P : X ≡p Y) → F (λ i → P i) → X ≡p Y\n\
           infer X Y P p = pick p\n"
      in
      accepts ~options:cubical (example "Y");
      rejects ~options:cubical (example "X") "unsolved metavariable");
  it "should compare named paths at a fresh point" (fun () ->
      let example path =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
module _ {A : Set} (x : A) (p : x ≡p x) where
  fixed : x ≡p x
  fixed i = x
  flip : x ≡p x → x ≡p x
  flip q i = q (~ i)
  test : fixed ≡p flip |}
        ^ path ^ "\n  test i = fixed\n"
      in
      accepts ~options:cubical (example "fixed");
      rejects ~options:cubical (example "p") "at the endpoint i1");
  it "should check deferred local interval clauses before leaving a block"
    (fun () ->
      let example rhs =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
test : zero ≡p zero
test = use
  where
  line : _
  line i = |}
        ^ rhs ^ {|
  use : zero ≡p zero
  use = line
|}
      in
      accepts ~options:cubical (example "zero");
      rejects ~options:cubical (example "suc zero") "at the endpoint i0";
      rejects ~options:cubical (example "absent") "not in scope");
  it "should check path lambdas, applications, and interval clauses" (fun () ->
      let path =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n\
           reflp : {A : Set} {x : A} → x ≡p x\n\
           reflp {x = x} = λ i → x\n\
           sym : {A : Set} {x y : A} → x ≡p y → y ≡p x\n\
           sym p = λ i → p (~ i)\n\
           cong : {A B : Set} (f : A → B) {x y : A} → x ≡p y → f x ≡p f y\n\
           cong f p i = f (p i)\n"
      in
      accepts ~options:cubical
        (path
       ^ "at0 : {A : Set} {x y : A} (p : x ≡p y) → p i0 ≡ x\n\
          at0 p = refl\n\
          inner : {A : Set} {x y : A} (p : x ≡p y) (i : I) →\n\
         \  cong (λ a → a) p i ≡ p i\n\
          inner p i = refl\n\
          outer : {A : Set} {x y : A} (p : x ≡p y) (i : I) →\n\
         \  p i ≡ cong (λ a → a) p i\n\
          outer p i = refl\n\
          at1 : {A : Set} {x y : A} (p : x ≡p y) → sym p i0 ≡ y\n\
          at1 p = refl\n\
          symsym : {A : Set} {x y : A} (p : x ≡p y) → sym (sym p) ≡p p\n\
          symsym p = reflp\n\
          congid : {A : Set} {x y : A} (p : x ≡p y) → cong (λ a → a) p ≡p p\n\
          congid p = reflp\n\
          eta : {A : Set} {x y : A} (p : x ≡p y) →\n\
         \  _≡_ {A = x ≡p y} (λ i → p i) p\n\
          eta p = refl\n\
          funExt : {A B : Set} {f g : A → B} → ((a : A) → f a ≡p g a) → f ≡p g\n\
          funExt h i a = h a i\n\
          square : {A : Set} {x : A} → PathP (λ i → x ≡p x) reflp reflp\n\
          square {x = x} i j = x\n\
          meets : {A : Set} {x y : A} (p : x ≡p y) → PathP (λ i → x ≡p p i) \
          reflp p\n\
          meets p i j = p (i ∧ j)\n\
          congcomp : {A B C : Set} (f : A → B) (g : B → C) {x y : A}\n\
         \  (p : x ≡p y) → cong (λ a → g (f a)) p ≡p cong g (cong f p)\n\
          congcomp f g p = reflp\n\
          two : PathP (λ i → ℕ) 1 1\n\
          two = λ _ → 1\n");
      rejects ~options:cubical
        (path ^ "bad : {A : Set} {x y : A} → x ≡p y\nbad {x = x} = λ i → x\n")
        "!= y of type";
      rejects ~options:cubical
        (path
       ^ "stay : {A : Set} {x : A} → x ≡p x\nstay {x = x} = λ (i : I) → x\n")
        "a lambda with a typed binder is a function";
      rejects ~options:cubical
        (path ^ "stay : {A : Set} {x : A} → x ≡p x\nstay {x = x} = λ {i} → x\n")
        "a path lambda binds one explicit interval variable";
      rejects ~options:cubical
        (path ^ "bad : {A : Set} {x y : A} → x ≡p y\nbad {x = x} i = x\n")
        "at the endpoint i1 of the path";
      rejects ~options:cubical
        (path
       ^ "data B : Set where\n\
         \  t f : B\n\
          bad : B → t ≡p t\n\
          bad t i = t\n\
          bad x = reflp\n")
        "do not all bind its interval variable";
      (* Paths of different endpoints are different. *)
      rejects ~options:cubical
        (path
       ^ "data B : Set where\n\
         \  t f : B\n\
          bad : (p : t ≡p f) → p i0 ≡ f\n\
          bad p = refl\n")
        "!=";
      rejects ~options:cubical
        (path
       ^ "data B : Set where\n\
         \  t f : B\n\
          bad : (p : t ≡p t) (i : I) → p i ≡ t\n\
          bad p i = refl\n")
        "!=";
      rejects ~options:cubical
        (path
       ^ "bad : {A : Set} {x : A} → x ≡p x → x ≡p x\n\
          bad p i with p i\n\
          ... | y = y\n")
        "rewrite or with in a clause that binds an interval variable";
      rejects ~options:cubical "postulate _~_ : Set\n{-# BUILTIN PATH _~_ #-}\n"
        "a PATH builtin outside Agda.Builtin.Cubical.Path";
      rejects "postulate _~_ : Set\n{-# BUILTIN PATH _~_ #-}\n"
        "the PATH builtin needs --cubical";
      standing_in ~name:"Agda.Builtin.Cubical.Path" "{-# BUILTIN PATH _~_ #-}\n"
        "not in scope: _~_");
  it "should check both faces after abstracting a path's later arguments"
    (fun () ->
      let total branch =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
total : (P : Bool → Bool) → ((x : Bool) → P x ≡p false) → P ≡p (λ _ → false)
total P never i x with P x | never x
... | false | _ = false
... | true  | q = |}
        ^ branch ^ "\n"
      in
      accepts ~options:cubical (total "q i");
      rejects ~options:cubical (total "false") "at the endpoint i0";
      rejects ~options:cubical (total "true") "at the endpoint i1");
  it "should preserve constructor faces under nested with-clauses" (fun () ->
      let split last =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
data Segment : Set where
  a b : Segment
  edge : a ≡p b
go : (f : Bool → Bool) → Segment → Bool
go f a with f true
... | true = true
... | false = false
go f b with f true
... | true = true
... | false = false
go f (edge i) with f true with f false
... | true | true = true
... | true | false = true
go f (edge i) | false | true = false
go f (edge i) | false | false = |}
        ^ last ^ "\n"
      in
      accepts ~options:cubical (split "false");
      rejects ~options:cubical (split "true") "at the endpoint i0");
  it "should check cubical subtypes and compare partial elements on faces"
    (fun () ->
      let sub =
        interval
        ^ "open import Agda.Builtin.Cubical.Sub renaming (primSubOut to outS)\n\
           ends : (i : I) → Partial (i ∨ ~ i) Bool\n\
           ends i (i = i0) = true\n\
           ends i (i = i1) = false\n\
           ends′ : (i : I) → Partial (~ i ∨ i) Bool\n\
           ends′ i (i = i1) = false\n\
           ends′ i (i = i0) = true\n"
      in
      accepts ~options:cubical
        (sub
       ^ "out-in : {A : Set} {φ : I} (x : A) → outS {φ = φ} (inS x) ≡ x\n\
          out-in x = refl\n\
          out-one : {A : Set} {u : Partial i1 A} (x : Sub A i1 u) →\n\
         \  outS x ≡ u 1=1\n\
          out-one x = refl\n\
          stuck : {A : Set} (φ : I) {u : Partial φ A} (x : Sub A φ u) →\n\
         \  outS x ≡ outS x\n\
          stuck φ x = refl\n\
          same : (i : I) → Sub Bool (i ∨ ~ i) (λ _ → true) →\n\
         \  Sub Bool (i ∨ ~ i) (λ { (i = i0) → true ; (i = i1) → true })\n\
          same i x = x\n\
          swap : (i : I) → Sub Bool (i ∨ ~ i) (ends i) →\n\
         \  Sub Bool (i ∨ ~ i) (ends′ i)\n\
          swap i x = x\n\
          start : Sub Bool i1 (λ _ → true) → Sub Bool (i0 ∨ i1) (λ _ → true)\n\
          start x = x\n");
      rejects ~options:cubical
        (sub ^ "bad : (i : I) → Sub Bool (i ∨ ~ i) (ends i)\nbad i = inS true\n")
        "!=";
      rejects ~options:cubical
        (sub
       ^ "bad : (i : I) → Sub Bool (i ∨ ~ i) (λ _ → true) →\n\
         \  Sub Bool (i ∨ ~ i) (ends i)\n\
          bad i x = x\n")
        "!=";
      rejects ~options:cubical
        (interval ^ "{-# BUILTIN SUB Sub #-}\n")
        "previous binding to Agda.Builtin.Cubical.Sub";
      rejects ~options:cubical
        (interval ^ "primitive\n  primSubOut : I\n")
        "declared only by Agda.Builtin.Cubical.Sub";
      standing_in ~name:"Agda.Builtin.Cubical.Sub"
        "open import Agda.Primitive.Cubical\n\
         {-# BUILTIN SUB Sub #-}\n\
         postulate inS : I\n\
         {-# BUILTIN SUBIN inS #-}\n"
        "SUBIN does not have the type of the builtin");
  it "should use the expected composition carrier when checking Glue sides"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source endpoint side base =
        Printf.sprintf
          {|open import Agda.Primitive.Cubical renaming (primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Sigma
open import Agda.Builtin.Bool
eq : Bool ≃ Bool
fst eq n = n
fst (equiv-proof (snd eq) n) = n , (λ _ → n)
snd (equiv-proof (snd eq) n) (x , p) i = p (~ i) , λ j → p (~ i ∨ j)
G : I → Set
G i = primGlue Bool {φ = i} (λ _ → Bool) (λ _ → eq)
test : (j : I) (x : G j) → PathP (λ _ → Σ Bool (λ _ → G j)) (true , x) (%s , x)
test j x k = primHComp
  (λ l → λ { (k = i0) → (true , prim^glue (λ { (j = i1) → %s }) (prim^unglue {φ = j} x))
           ; (k = i1) → (true , x) })
  (%s , x)
|}
          endpoint side base
      in
      Source_cases.accepts ~options ~bare:true (source "true" "x" "true");
      let reject program = Source_cases.rejects ~options ~bare:true program in
      reject (source "true" "false" "true") "on the glue face";
      reject (source "true" "x" "false") "false , x !=";
      reject (source "false" "x" "true") "at the endpoint i1");
  it "should infer the face of a local system from its use in hcomp" (fun () ->
      let source last =
        interval ^ "use : I → ℕ\nuse i = primHComp sys 0\n  where\n"
        ^ "    sys = λ { j (i = i0) → 0 ; j (i = i1) → " ^ last ^ " }\n"
      in
      accepts ~options:cubical (source "0");
      rejects ~options:cubical (source "1") "0 != 1";
      accepts ~options:cubical
        (interval
       ^ {|
open import Agda.Builtin.Cubical.Equiv
asEquiv : (P : I → Set) → P i0 ≃ P i1
asEquiv P = pathToEquiv P
|}
        ))
