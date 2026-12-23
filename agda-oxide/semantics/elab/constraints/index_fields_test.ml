let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  Index_cycles_test.register it;
  Index_constructors_test.register it;
  Index_dependencies_test.register it;
  Index_forced_fields_test.register it;
  Index_nested_fields_test.register it;
  Index_partial_eta_test.register it;
  Index_paths_test.register it;
  Index_symbolic_test.register it;
  Index_parameters_test.register it;
  it "should recover the next projected endpoint after a dependent split"
    (fun () ->
      let source goal =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Nat using (Nat)
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
T : Nat → Nat → Set
T a b = Σ Nat λ _ → Σ Nat λ _ → Σ Nat λ _ →
  Σ Nat λ x → Σ Nat λ y → Σ (a ≡ x) λ _ → Σ (b ≡ y) λ _ → x ≡ y
via : ∀ {a b : Nat} → a ≡ b → a ≡ b
via p = p
law : ∀ a b → T a b → %s
law a b = λ (_ , _ , _ , x , y , ax , by , xy) →
  case via ax of λ { refl → case via by of λ { refl → xy } }
|}
          goal
      in
      accepts ~bare:true (source "a ≡ b");
      rejects ~bare:true (source "b ≡ a") "!=<");
  it "should infer the free context after splitting its paired index" (fun () ->
      let source result =
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data C : Nat → Set where
  z : C zero
  s : {n : Nat} → C n → C (suc n)
record Pair (m n : Nat) : Set where
  constructor pair
  field
    left : C m
    right : C n
data OK : {m : Nat} → C m → Set where
  unit : OK z
data Both {m : Nat} (a : C m) : {n : Nat} → C n → Set where
  base : OK a → Both a z
  step : ∀ {n} {y : C n} → OK a → Both a (s y)
valid : ∀ {m n} → Pair m n → Set
valid (pair x y) = Both x y
use : ∀ {m} {x : C m} → OK x → Nat
use unit = zero
test : ∀ {m n} {p : Pair m n} → valid p → Nat
test (base ok) = use ok
test (step ok) = |}
        ^ result ^ "\n"
      in
      accepts ~bare:true (source "use ok");
      rejects ~bare:true (source "use {zero} {z} ok") "!=<");
  it "should refine an eta field from two projections of another slot"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(eta = "") ?(proof = "refl") equation conclusion =
        {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
record Pair : Set where
|}
        ^ eta
        ^ {|  constructor pair
  field left right : Nat
open Pair using (left; right)
record Bundle : Set where
  constructor pack
  field inner : Pair
open Bundle using (inner)
test : (s : Bundle) (p : Pair) → |}
        ^ equation ^ " → " ^ conclusion ^ "\ntest s p " ^ proof ^ " = refl\n"
      in
      let forward = "left p ≡ right (inner s)" in
      let backward = "right (inner s) ≡ left p" in
      let accept source = accepts ~bare:true ~options source in
      let reject source = rejects ~bare:true ~options source in
      accept (source forward backward);
      accept (source backward forward);
      accept (source forward "p ≡ pair (right (inner s)) (right p)");
      reject (source forward "left p ≡ left (inner s)") "!=<";
      reject (source forward "p ≡ pair (right (inner s)) (left p)") "!=<";
      reject
        (source ~eta:"  no-eta-equality\n" forward backward)
        "cannot decide whether the constructor refl applies";
      reject
        (source ~proof:"refl refl" (forward ^ " → " ^ forward) backward)
        "cannot eliminate the reflexive equation");
  it "should refine the first flexible variable through a single projection"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source result =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record Box : Set where
  constructor box
  field get : Nat
choose : Nat → Box
choose zero = box zero
choose (suc n) = box n

test : (x n : Nat) → choose n ≡ box x → Box.get (choose n) ≡ |}
        ^ result ^ {|
test x n refl = refl
|}
      in
      accepts ~bare:true ~options (source "x");
      rejects ~bare:true ~options (source "n") "!=<");

  it "should solve an eta record index by projecting a stuck computation"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(eta = "") equation field =
        {|open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Pair : Set where
|}
        ^ eta
        ^ {|  constructor pair
  field fst snd : Nat
choose : Nat → Pair
choose zero = pair zero zero
choose (suc n) = pair n n
test : (n x y : Nat) → |}
        ^ equation ^ " → Pair.fst (choose n) ≡ " ^ field
        ^ "\ntest n x y refl = refl\n"
      in
      let forward = "choose n ≡ pair x y" in
      accepts ~bare:true ~options (source forward "x");
      accepts ~bare:true ~options (source "pair x y ≡ choose n" "x");
      rejects ~bare:true ~options (source forward "y") "!=<";
      let stuck text =
        rejects ~bare:true ~options text
          "cannot decide whether the constructor refl applies"
      in
      stuck (source ~eta:"  no-eta-equality\n" forward "x");
      stuck (source "choose n ≡ pair x x" "x");
      stuck (source "choose n ≡ pair n y" "x"));
  it "should infer the index of a partially applied dependent pair family"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let family =
        {|
open import Agda.Builtin.Sigma
F : ℕ → Set → Set
F zero A = Σ A (λ _ → A)
F (suc n) A = (x y : A) → F n (x ≡ y)
T : ℕ → Set₁
T n = Σ Set (F n)
carrier : {n : ℕ} → T n → Set
carrier = fst
extract : {n : ℕ} (p : T n) → F n (carrier p)
extract = snd

|}
      in
      accepts ~options
        (family
       ^ {|
get : (n : ℕ) → T n → Set
get n p = carrier p
use : (n : ℕ) (p : T (suc n)) → (x y : fst p) → F n (x ≡ y)
use n p x y = extract p x y
|}
        );
      rejects ~options
        (family ^ {|
bad : (p : T zero) → F 1 (fst p)
bad p = extract p
|})
        "!=<";
      rejects ~options
        (family ^ {|
bad : (n : ℕ) (p : T n) → carrier p ≡ ℕ
bad n p = refl
|})
        "!=<";
      rejects ~options
        (family ^ {|
bad : Set
bad = carrier _
|})
        "unsolved metavariable");
  it "should bound inversion under a family missing two arguments" (fun () ->
      let source =
        {|
open import Agda.Builtin.Sigma
F : ℕ → Set → Set → Set
F zero A B = Σ A (λ _ → B)
F (suc n) A B = (x y : A) → F n (x ≡ y) B
data K (g : Set → Set → Set) : Set₁ where
  box : K g
get : {n : ℕ} → K (F n) → ℕ
get {n} p = n
use : (n : ℕ) (p : K (F n)) → ℕ
use n p = get p
|}
      in
      rejects
        ~options:"{-# OPTIONS --safe --without-K --inversion-max-depth=1 #-}\n"
        source "unsolved metavariable";
      accepts
        ~options:"{-# OPTIONS --safe --without-K --inversion-max-depth=2 #-}\n"
        source);
  it "should bound argument problems independently of nested inversions"
    (fun () ->
      let shallow =
        "{-# OPTIONS --safe --without-K --inversion-max-depth=1 #-}\n"
      in
      let deeper =
        "{-# OPTIONS --safe --without-K --inversion-max-depth=2 #-}\n"
      in
      let full =
        {|
F : ℕ → Set
F zero = ℕ
F (suc n) = F n → ℕ
data K (g : Set) : Set₁ where
  box : K g
get : {n : ℕ} → K (F n) → ℕ
get {n} p = n
use : (n : ℕ) (p : K (F n)) → ℕ
use n p = get p
|}
      in
      rejects ~options:shallow full "unsolved metavariable";
      accepts ~options:deeper full;
      accepts ~options:deeper
        {|
open import Agda.Builtin.Sigma
F : ℕ → Set → Set
F zero A = Σ A (λ _ → A)
F (suc n) A = (x y : A) → F n (x ≡ y)
T : ℕ → Set₁
T n = Σ Set (F n)
carrier : {n : ℕ} → T n → Set
carrier = fst
get : (n : ℕ) → T (suc n) → Set
get n p = carrier p
|});
  it "should distinguish dependent and independent clashes inside a record"
    (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      let record =
        {|
record Tagged : Set₁ where
  constructor tag
  field
    A : Set
    x : A
    n : ℕ
|}
      in
      accepts ~options (record ^ "ok : tag ℕ 0 0 ≡ tag ℕ 1 1 → ⊥\nok ()\n");
      rejects ~options
        (record ^ "bad : tag ℕ 0 0 ≡ tag ℕ 1 0 → ⊥\nbad ()\n")
        "cannot eliminate the reflexive equation Nat = Nat without K");
  it "should solve only variables at the equation type under size subtyping"
    (fun () ->
      let options = "{-# OPTIONS --sized-types #-}\n" in
      let data = "open import Agda.Builtin.Size\ndata D : Size → Set where\n" in
      accepts ~options
        (data
       ^ {|
widen : ∀ {s} {i : Size< s} (x : D s) (y : D i) → _≡_ {A = D s} x y → ℕ
widen x y refl = 0
other : ∀ {s} {i : Size< s} (x : D i) (y : D s) → _≡_ {A = D s} x y → ℕ
other x y refl = 0
|}
        );
      rejects ~options
        (data
       ^ {|
bad : ∀ {s} {i j : Size< s} (x : D i) (y : D j) → _≡_ {A = D s} x y → ℕ
bad x y refl = 0
|}
        )
        "cannot decide whether the constructor refl applies: y ≟ x");
  it "should preserve erasure when a split solves a run-time variable"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      accepts ~options
        {|
postulate tag : @0 ℕ → ℕ
ok : (@0 n : ℕ) (m : ℕ) → tag n ≡ m → ℕ
ok n m refl = m
keep : (@0 n : ℕ) (m : ℕ) → n ≡ m → ℕ
keep n m refl = m
opposite : (@0 n : ℕ) (m : ℕ) → m ≡ n → ℕ
opposite n m refl = m
@0 erased : (@0 n : ℕ) (m : ℕ) → n + 0 ≡ m → ℕ
erased n m refl = m
|};
      rejects ~options
        "bad : (@0 n : ℕ) (m : ℕ) → n + 0 ≡ m → ℕ\nbad n m refl = m\n"
        "cannot use n + 0 as a run-time solution for m");
  it "should keep erased lambda binders until their uses are checked" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let family quantity =
        "test : (f : " ^ quantity ^ "ℕ → ℕ) (g : @0 ℕ → ℕ)"
        ^ {|
       → @0 _≡_ {A = @0 ℕ → ℕ} g (λ (@0 x) → f x)
       → @0 ℕ → ℕ
test f g refl = g
|}
      in
      accepts ~options (family "@0 ");
      rejects ~options (family "")
        "cannot use λ x → f x as a run-time solution for g");
  it "should compare partial constructor indices as functions" (fun () ->
      let family =
        {|
data N : Set where
  z : N
  s : N → N
  plus : N → N → N
data D : (N → N) → Set where
  c : D s
  d : (x : N) → D (plus x)
  e : D (λ x → s x)
|}
      in
      rejects
        (family ^ "f : D s → N\nf c = z\nf e = s z\n")
        "cannot decide whether the constructor d applies";
      accepts (family ^ "p : s ≡ (λ x → s x)\np = refl\n");
      rejects
        (family ^ "no : plus z ≡ plus (s z) → ⊥\nno ()\n")
        "cannot decide whether the constructor refl applies");
  it "should ensure that injectivity peels equal constructors" (fun () ->
      accepts
        {|
suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-injective refl = refl
∷-injective : ∀ {x y : ℕ} {xs ys} → x ∷ xs ≡ y ∷ ys → xs ≡ ys
∷-injective refl = refl
deep : ∀ {m n} → suc (suc m) ≡ suc (suc n) → m ≡ n
deep refl = refl
|});
  it "should invert linear eta record indices beneath a list constructor"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let pair =
        "record Pair : Set where\n  constructor pair\n  field fst snd : ℕ\n"
      in
      let family index =
        "data D : List Pair → Set where\n  wrap : (x y z : ℕ) → D (" ^ index
        ^ " ∷ [])\n"
      in
      let linear = family "pair x y" in
      let injective =
        "inj : ∀ x y u v → wrap x y u ≡ wrap x y v → u ≡ v\n\
         inj x y u v refl = refl\n"
      in
      accepts ~options (pair ^ linear ^ injective);
      accepts ~options (pair ^ family "pair y x" ^ injective);
      rejects ~options (pair ^ family "pair x x" ^ injective) "without K";
      rejects ~options
        (pair ^ linear
       ^ "bad : ∀ x y z (p : wrap x y z ≡ wrap x y z) → p ≡ refl\n\
          bad x y z refl = refl\n")
        "cannot eliminate the reflexive equation z = z without K";
      rejects ~options
        ("record Pair : Set where\n\
         \  constructor pair\n\
         \  field\n\
         \    .fst : ℕ\n\
         \    snd : ℕ\n" ^ linear ^ injective)
        "without K")
