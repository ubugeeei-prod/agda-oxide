let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should exclude a binary relation only for a rigid function result"
    (fun () ->
      let st = Term.create () in
      let a = Term.fresh_meta st and b = Term.fresh_meta st in
      let arrow result =
        Term.VPi
          ( Term.explicit "x",
            Term.VFlex (a, []),
            { env = [ { Term.operand_raw = result } ]; body = Term.Var 1 } )
      in
      let param = Term.VRigid (0, []) and hole = Term.VFlex (b, []) in
      let relation = arrow (arrow param) in
      Unify.postpone st Unify.Solve 1 relation (arrow hole);
      let q = List.hd st.postponed in
      let check expected right =
        let test left right =
          Test.assert_eq ~expected
            (Instances.Blockers.result_conflict st { q with left; right })
        in
        test relation right;
        test right relation
      in
      check false (arrow hole);
      check true (arrow param);
      check false relation;
      Term.freeze_meta st b;
      check true (arrow hole));
  it "should distinguish a projected family from a constant arrow" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source arg tag =
        Printf.sprintf
          {|
open import Agda.Primitive
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
record Box (ℓ : Level) : Set (lsuc ℓ) where
  no-eta-equality
  field carrier : Set ℓ
open Box
record Mark {ℓ} (X : Set ℓ) : Set where
  field tag : Bool
instance
  constant : ∀ {a b} {A : Set a} {B : Set b} → Mark (A → B)
  constant .Mark.tag = true
  {-# OVERLAPPING constant #-}
  family : ∀ {a b} {A : Set a} {P : A → Set b} → Mark ((x : A) → P x)
  family .Mark.tag = false
  {-# OVERLAPPABLE family #-}
use : ∀ {a} {X : Set a} ⦃ _ : Mark X ⦄ → Bool
use ⦃ inst ⦄ = Mark.tag inst
module _ {a b} (A : Box a) (F : A .carrier → Box b) (y : A .carrier) where
  S = (x : A .carrier) → F %s .carrier
  law : use {X = S} ≡ %s
  law i = %s
|}
          arg tag tag
      in
      accepts ~bare:true ~options (source "x" "false");
      accepts ~bare:true ~options (source "y" "true");
      rejects ~bare:true ~options (source "y" "false")
        "false != true at the endpoint";
      rejects ~bare:true ~options (source "x" "true")
        "true != false at the endpoint");
  it
    "should rule out a constant product when a path endpoint applies the pair \
     index" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source family law =
        Printf.sprintf
          {|
open import Agda.Primitive
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
record Choice {ℓ} (X : Set ℓ) (k : Level) : Set where
  field tag : Bool
instance
  default : ∀ {a} {X : Set a} → Choice X a
  default .Choice.tag = false
  {-# INCOHERENT default #-}
  product : ∀ {a b u v} {X : Set a} {Y : Set b}
          → ⦃ Choice X u ⦄ → ⦃ Choice Y v ⦄
          → Choice (Σ X (λ _ → Y)) (u ⊔ v)
  product .Choice.tag = true
  {-# OVERLAPPABLE product #-}
use : ∀ {a b} {X : Set a} ⦃ _ : Choice X b ⦄ → X → Bool
use ⦃ inst ⦄ _ = Choice.tag inst
module _ {a b} (A : Set a) (B : Set b) where
  S = Σ (A → B) (λ f → (x y : A) → x ≡ y → %s)
  %s
|}
          family law
      in
      accepts ~bare:true ~options
        (source "f x ≡ f y" "test : S → Bool\n  test p = use p");
      rejects ~bare:true ~options
        (source "x ≡ y" "test : (p : S) → use p ≡ false\n  test p i = false")
        "false != true at the endpoint");
  it "should reject constant product candidates with a nested varying index"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source binder index carrier =
        {|
open import Agda.Primitive
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
record Code |}
        ^ binder
        ^ {| : Set where
  field val : Bool
data Wrap {ℓ} (X : Set ℓ) : Set ℓ where
  wrap : X → Wrap X
record Choice {ℓ} (X : Set ℓ) (k : Level) : Set where
  field tag : Bool
instance
  default : ∀ {a} {X : Set a} → Choice X a
  default .Choice.tag = false
  {-# INCOHERENT default #-}
  product : ∀ {a b u v} {X : Set a} {Y : Set b}
          → ⦃ Choice X u ⦄ → ⦃ Choice Y v ⦄
          → Choice (Σ X (λ _ → Y)) (u ⊔ v)
  product .Choice.tag = false
  {-# OVERLAPPABLE product #-}
  family : ∀ {a b u} {X : Set a} {P : X → Set b} → ⦃ Choice X u ⦄ → Choice (Σ X (λ x → Wrap (P x))) u
  family .Choice.tag = true
  {-# OVERLAPPING family #-}
S : ∀ {ℓ} → Set ℓ → Set ℓ
S A = Σ Nat (λ n → Wrap (A → Code |}
        ^ index
        ^ {|))
use : ∀ {a b} {X : Set a} ⦃ _ : Choice X b ⦄ → X → X → Bool
use ⦃ inst ⦄ _ _ = Choice.tag inst
test : ∀ {ℓ} {A : Set ℓ} → S A → S A → Bool
test (m , p) (n , q) = use |}
        ^ carrier ^ {|(m , p) (n , q)
|}
      in
      let erased = "(@0 n : Nat)" and explicit = "{X = S _} " in
      accepts ~bare:true ~options (source erased "n" "");
      accepts ~bare:true ~options (source erased "n" explicit);
      rejects ~bare:true ~options
        (source erased "zero" explicit)
        "Resolve instance";
      rejects ~bare:true ~options
        (source ".(n : Nat)" "n" explicit)
        "Resolve instance");
  it "should count written arguments before accepting a function instance"
    (fun () ->
      let source carrier =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_)
data Exp : Set where
  v : Nat → Exp
data Ne : Set where
  v : Nat → Ne
record Monotone (A B : Set) : Set where
  field _[_] : A → B → A
open Monotone {{...}}
postulate
  instance
    obj : Monotone Exp Nat
    fn : Monotone |}
        ^ carrier ^ {| Nat
  test : v zero [ zero ] ≡ v zero
|}
      in
      accepts ~bare:true (source "(Nat → Exp)");
      rejects ~bare:true (source "Ne") "candidates obj, fn");
  it "should compare the result of a partially applied constructor in trials"
    (fun () ->
      let source other =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
data Exp : Set where
  v : Nat → Exp
data Ne : Set where
  v : Nat → Ne
record Ops (A : Set) : Set where
  field
    q : A → A
    id : A
open Ops {{...}}
instance
  ops : Ops (Nat → Exp)
  Ops.q ops x = x
  Ops.id ops = v
|}
        ^ other
        ^ {|
_≗_ : {A B : Set} → (A → B) → (A → B) → Set
f ≗ g = ∀ x → f x ≡ g x
test : q v ≗ id
test zero = refl
test (suc _) = refl
|}
      in
      accepts ~bare:true
        (source
           {|
  nat : Ops (Nat → Nat)
  Ops.q nat x = x
  Ops.id nat x = x
|});
      rejects ~bare:true
        (source
           {|
  neutral : Ops (Nat → Ne)
  Ops.q neutral x = x
  Ops.id neutral = v
|})
        "cannot match on a value of type")
