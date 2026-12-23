let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head targets" @@ fun it ->
  it "should resolve a projected index before expanding the paired tree"
    (fun () ->
      let check eval_mode depth other point =
        let source =
          Printf.sprintf
            {|{-# OPTIONS --safe --without-K --lossy-unification #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)

data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  later : (Nat → Tree) → Tree
grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = later (λ y → fork (grow n x) (grow n x))
record Cast (A B : Set) : Set where
  field convert : A → B
open Cast {{...}} using (convert)
instance
  toNat : Cast Nat Nat
  toNat .convert = suc%s
Pair = Σ Nat (λ _ → Tree)
module Build (i : Nat) where
  make : Nat → Pair
  make n = n , grow %d n
  data Same : Pair → Pair → Set where
    refl : {x : Pair} → Same x x
  step : (n : Nat) → Same (make n) (make n)
  step n = refl
  test : (n : Nat) → Same (make (convert n)) (make (convert n))
  test n = step (convert %s)
|}
            other depth point
        in
        Check.run ~eval_mode ~max_steps:18_000 ~path:"Demo.agda"
          (Source.of_string source)
      in
      List.iter
        (fun mode ->
          Test.require
            (Result.is_ok (check mode 9 "" "n"))
            "expanded the paired tree";
          let reject extra point why =
            let error = Result.get_error (check mode 2 extra point) in
            Test.assert_eq ~expected:Check.Typing error.kind;
            Test.require (Test.contains error.message why) error.message
          in
          reject "" "(suc n)" "!=<";
          reject "\n  ident : Cast Nat Nat\n  ident .convert n = n" "n"
            "candidates")
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should infer both images before comparing projections under a section"
    (fun () ->
      let options = "{-# OPTIONS --without-K --lossy-unification #-}\n" in
      let source first tail proof =
        Printf.sprintf
          {|open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.List using (List; []; _∷_)
data Other : Set where
  _∷_ : Nat → Other → Other

data _≡_ {A : Set} : A → A → Set where
  refl : {x : A} → x ≡ x

LC : {X Y : Set} → (X → Y) → Set
LC f = ∀ {x y} → f x ≡ f y → x ≡ y

module _ (A : Set) where
  Pair : A → Set
  Pair a = Σ A (λ _ → a ≡ a)
  get : (a : A) → Pair a → A
  get _ = fst
  postulate
    join : {a : A} → LC (get a)
postulate
  ap : {X Y : Set} (f : X → Y) {x y : X} → x ≡ y → f x ≡ f y
  ap₂ : {X Y Z : Set} (f : X → Y → Z) {x x' : X} {y y' : Y}
      → x ≡ x' → y ≡ y' → f x y ≡ f x' y'

example : (n : Nat) (p q : n ≡ n) →
  _≡_ {List (Σ Nat (λ _ → Pair Nat n))} ((n , (zero , p)) ∷ []) ((n , (%s , q)) ∷ %s)
example n p q = ap₂ _∷_ (ap (n ,_) (join Nat %s)) refl
|}
          first tail proof
      in
      accepts ~bare:true ~options (source "zero" "[]" "refl");
      rejects ~bare:true ~options (source "n" "[]" "refl") "!=<";
      rejects ~bare:true ~options
        (source "zero" "((n , (zero , q)) ∷ [])" "refl")
        "!=<";
      rejects ~bare:true ~options (source "zero" "[]" "_") "unsolved");
  it "should recover distinct pair endpoints before checking their images"
    (fun () ->
      let options = "{-# OPTIONS --without-K --lossy-unification #-}\n" in
      let source first =
        Printf.sprintf
          {|open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Nat using (Nat; zero)

data _≡_ {A : Set} : A → A → Set where
  refl : {x : A} → x ≡ x

module _ (A B : Set) where
  Pair = Σ A (λ _ → B)
  get : Pair → A
  get = fst

  postulate
    join : {x y : Pair} → get x ≡ get y → x ≡ y

example : (n : Nat) → (zero , zero) ≡ (%s , n)
example n = join Nat Nat refl
|}
          first
      in
      accepts ~bare:true ~options (source "zero");
      rejects ~bare:true ~options (source "n") "!=<");
  it "should check a section before the pointwise proof of its argument"
    (fun () ->
      let source ?(reverse = false) ?(body = "inv (q _) (g _)") ?(proof = "law")
          apply section =
        let pair f = if reverse then "(" ^ f ^ " , u)" else "(u , " ^ f ^ ")" in
        Printf.sprintf
          {|
{-# OPTIONS --erasure #-}
module test where
open import Agda.Builtin.Sigma
infixr 0 _$_
_$_ : ∀ {a b} {A : Set a} %s
f $ x = f x

record Lift (A : Set) : Set where
  constructor lift
  field lower : A
open Lift

module M (R : ∀ {l} {X : Set l} → X → X → Set l)
         (I S : Set) (h : S → I) (A B : I → Set) where
  infix 4 _≡_
  _≡_ : ∀ {l} {X : Set l} → X → X → Set l
  _≡_ = R
  postulate
    cong : ∀ {a b} {A : Set a} {B : Set b} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
    inv : {X Y : Set} → X ≡ Y → Y → X
    w : (∀ i → A i ≡ B i) → ∀ i → A i ≡ B i
    family : ∀ i → A i ≡ B i
  lemma : ∀ i → A i ≡ B i
  lemma i = w family i
  postulate
    combine : (i : I) → A i ≡ B i → A i ≡ B i
    law : (λ i → combine i (family i)) ≡ lemma
    ext : {X : Set} {P : X → Set} {f g : (x : X) → P x} → ((x : X) → f x ≡ g x) → f ≡ g
  test : (u v : S) (g : (s : Lift S) → B (h (lower s))) →
    %s ≡ %s
  test u v g = cong (%s) $ ext λ x → cong (λ (q : ∀ i → A i ≡ B i) → %s) $ %s
|}
          apply
          (pair
             "(λ x → inv (combine (h (lower x)) (family (h (lower x)))) (g x))")
          (pair "(λ x → inv (lemma (h (lower x))) (g x))")
          section body proof
      in
      let check apply =
        accepts ~bare:true (source apply "u ,_");
        accepts ~bare:true (source ~reverse:true apply "_, u");
        rejects ~bare:true (source apply "v ,_") "!=<";
        rejects ~bare:true (source ~reverse:true apply "_, v") "!=<";
        rejects ~bare:true
          (source ~body:"inv (lemma _) (g _)" apply "u ,_")
          "!=<";
        rejects ~bare:true
          (source ~body:"inv (q _) (g (lift v))" apply "u ,_")
          "!=<";
        rejects ~bare:true (source ~body:"_" apply "u ,_") "unsolved";
        rejects ~bare:true (source ~proof:"_" apply "u ,_") "unsolved"
      in
      check "{B : Set b} → (A → B) → A → B";
      check "{@0 B : A → Set b} → ((x : A) → B x) → (x : A) → B x");
  it "should infer an inverse without specializing hidden fields of the map"
    (fun () ->
      let options = "{-# OPTIONS --cubical-compatible --safe #-}\n" in
      let source arguments =
        {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
Proof : Set → Set
Proof A = {x y : A} → (a b : x ≡ y) → a ≡ b

record G : Set₁ where
  field
    A : Set
    p : Proof A

Pack : Set₁
Pack = Σ Set Proof

record Iso (A B : Set₁) : Set₁ where
  constructor iso
  field
    f : A → B
    g : B → A
    fg : ∀ x → f (g x) ≡ x
    gf : ∀ x → g (f x) ≡ x

by-refl : {A : Set₁} → (x : A) → x ≡ x
by-refl _ = refl

mk : {A B : Set₁} → (f : A → B) → (g : B → A) →
     (∀ x → f (g x) ≡ x) → (∀ x → g (f x) ≡ x) → Iso A B
mk f g fg gf = iso f g fg gf

pair : Iso G Pack
pair = mk |}
        ^ arguments ^ "\n"
      in
      let valid = "(λ g → G.A g , G.p g) " in
      let accept arguments = accepts ~bare:true ~options (source arguments) in
      let reject arguments = rejects ~bare:true ~options (source arguments) in
      accept (valid ^ "_ by-refl by-refl");
      accept (valid ^ "(λ v → record { A = fst v; p = snd v }) by-refl by-refl");
      reject "(λ g → G.A g , G.A g) _ by-refl by-refl" "!=<";
      reject (valid ^ "_ (λ x → x) by-refl") "!=<";
      reject (valid ^ "_ by-refl (λ x → x)") "!=<";
      reject (valid ^ "_ _ _") "unsolved";
      reject (valid ^ "_ by-refl _") "unsolved";
      reject (valid ^ "{_} by-refl by-refl") "unexpected hidden argument";
      let checked = source (valid ^ "_ by-refl by-refl") in
      accepts ~bare:true ~options
        (checked
       ^ {|
record At (A B : Set₁) (f : A → B) : Set₁ where
  field item : Iso A B
at : {A B : Set₁} → (f : A → B) → (g : B → A) →
      (∀ x → f (g x) ≡ x) → (∀ x → g (f x) ≡ x) → At A B f
at f g fg gf = record { item = mk f g fg gf }
indexed : At G Pack (λ g → G.A g , G.p g)
indexed = at {G} {Pack} (λ g → G.A g , G.p g) _ by-refl by-refl
|}
        );
      rejects ~bare:true ~options
        (checked
       ^ {|
record Tagged (A B C : Set₁) : Set₁ where
  field item : Iso A B
tag : {A B : Set₁} → (f : A → B) → (g : B → A) →
      (∀ x → f (g x) ≡ x) → (∀ x → g (f x) ≡ x) → Tagged A B G
tag f g fg gf = record { item = mk f g fg gf }
bad : Tagged G Pack Pack
bad = tag (λ g → G.A g , G.p g) _ by-refl by-refl
|}
        )
        "Tagged G");
  it "should settle the section level before comparing transported functions"
    (fun () ->
      let source target =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K --lossy-unification #-}
module Demo where
open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
O : (a : Level) → Set (lsuc a)
O a = Σ (Set a) (λ X → X → X → Set a)
O₂ : (a : Level) → Set (lsuc a)
O₂ a = Σ (Set a) (λ X → X → X → Set a)
transport : ∀ {a b} {X : Set a} (P : X → Set b) {x y : X} → x ≡ y → P y → P x
transport P refl v = v
F : ∀ {a b} → O a → O b → O (a ⊔ b)
F x y = Σ (fst x) (λ _ → fst y) , (λ _ _ → Σ (fst x) (λ _ → fst y))
Law : ∀ {a b} → O a → (O b → O (a ⊔ b)) → Set (lsuc (a ⊔ b))
Law {b = b} x f = (y : O b) → f y ≡ F x y
Law₂ : ∀ {a b} → O a → (O b → O (a ⊔ b)) → Set (lsuc (a ⊔ b))
Law₂ {b = b} x f = (y : O b) → f y ≡ F x y
box : ∀ {a} → O a → O a
box x = fst x , (λ _ _ → fst x)
module _ {a : Level} (x : O a) (p : x ≡ box x) where
  exp : ∀ {b} → O₂ b → O (a ⊔ b)
  exp y = F x y
  lemma : Law₂ {a} {a} %s
  lemma y = refl
  test : Law {a} {a} x (λ z → exp z)
  test = transport (λ u → Law u (λ z → exp z)) p lemma
|}
          target
      in
      List.iter
        (fun eval_mode ->
          let check target =
            Check.run ~eval_mode ~max_steps:2800 ~path:"Demo.agda"
              (Source.of_string (source target))
          in
          Test.require
            (Result.is_ok (check "(box x) exp"))
            "transport should reuse the solved domain level";
          let error = Result.get_error (check "(F x x) (F (F x x))") in
          Test.assert_eq ~expected:Check.Typing error.kind;
          Test.require (Test.contains error.message "!=<") error.message)
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should take omitted records from the target before their proof" (fun () ->
      let source target proof =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Cubical.Path using (_≡_)

_$_ : {A : Set} {B : A → Set} → ((a : A) → B a) → (a : A) → B a
f $ a = f a
data Tree : Set where
  leaf : Tree
  fork : Tree → Tree → Tree
grow : Nat → Tree
grow zero = leaf
grow (suc n) = fork (grow n) (grow n)

record Marked : Set where
  field
    value : Nat
    mark : Tree
open Marked
large : Nat → Marked
large n .value = n
large n .mark = grow 12

module _ (same : {f g : Marked} → value f ≡ value g → f ≡ g) where
  test : (n : Nat) → large n ≡ large %s
  test n = same $ %s
|}
          target proof
      in
      List.iter
        (fun eval_mode ->
          let check target proof =
            Check.run ~eval_mode ~max_steps:5_000 ~path:"Demo.agda"
              (Source.of_string (source target proof))
          in
          Test.require (Result.is_ok (check "n" "λ i → n")) "compared the marks";
          let reject target proof why =
            let error = Result.get_error (check target proof) in
            Test.require (Test.contains error.message why) error.message
          in
          (* The mismatch names the endpoint that the target asks for. *)
          reject "(suc n)" "λ i → n" "n != suc n of type Nat";
          reject "n" "_" "unsolved")
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ])
