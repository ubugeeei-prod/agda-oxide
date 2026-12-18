let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head order" @@ fun it ->
  it "should use the record target to check a path in a pattern lambda"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source application point =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
open import Agda.Primitive.Cubical
record Box (A : Set) : Set where
  field value : A → Bool
record Class : Set where
  constructor witness
instance
  here : Class
  here = witness
postulate
  wrap : {A : Set} → ⦃ Class ⦄ → Bool → (I → A → Bool) → Box A
  _$_ : {A B : Set} → ⦃ Class ⦄ → (A → B) → A → B
  ident : {A : Set} → Box A → Box A
test : Box (Σ Bool (λ x → x ≡ x))
test = |}
        ^ application ^ "wrap true (λ i (x , q) → q " ^ point ^ ")\n"
      in
      List.iter
        (fun prefix ->
          accepts ~bare:true ~options (source prefix "i");
          rejects ~bare:true ~options (source prefix "true") "Bool !=< I")
        [ ""; "ident $ " ]);
  it "should infer projected endpoints before checking their common image"
    (fun () ->
      let source field codomain =
        Printf.sprintf
          {|
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
record E (A B : Set) : Set where
  field to : A → B
forward : {A B : Set} → E A B → A → B
forward = E.to
open E
postulate
  eqE : {A B : Set} (e : E A B) {x y : A} → E (to e x ≡ to e y) (x ≡ y)
r : {A : Set} (x : A) → x ≡ x
r x = refl
law : E Bool %s → true ≡ false
law e = %s (eqE e) (r _)
|}
          codomain field
      in
      List.iter
        (fun field ->
          accepts (source field "⊤");
          rejects (source field "Bool") "!=<")
        [ "to"; "forward" ]);
  it
    "should infer hidden function parameters from the equality before \
     substitution" (fun () ->
      let source argument =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_)
postulate
  subst : {A : Set₁} (P : A → Set) {x y : A} → x ≡ y → P x → P y
  R : Nat → Nat → Set
  F : Nat → {x y : Nat} → Nat → Nat → R x y → Set
  law : ∀ i j → (λ {x y} → F i {x} {y}) ≡ F j
test : ∀ i j a (r : R a a) → F i a a r → F j a a r
test i j a r p = subst (λ f → f _ _ r) (law i j) |}
        ^ argument ^ "\n"
      in
      accepts ~bare:true (source "p");
      rejects ~bare:true (source "r") "!=<");
  it "should infer an applied fold's accumulator from its lambda seed"
    (fun () ->
      let source body =
        {|open import Agda.Builtin.List using (List; []; _∷_)
fold : {A B : Set} → (A → B → B) → B → List A → B
fold f b [] = b
fold f b (x ∷ xs) = f x (fold f b xs)
count : List ℕ → ℕ → ℕ
count xs k = fold (λ where
  x f n → |}
        ^ body ^ ") (λ n → n) xs k\n"
      in
      accepts
        (source "f (suc n)"
       ^ "test : count (zero ∷ zero ∷ []) 3 ≡ 5\ntest = refl\n");
      rejects (source "f true") "!=<";
      rejects (source "f n" ^ "bad : count [] 1 ≡ 2\nbad = refl\n") "!=";
      rejects (source "f _") "unsolved");
  it "should use the path carrier for both sides of an overloaded section"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source section =
        {|module Demo where
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
data A : Set where
  _·_ : A → A → A
  e : A
  edge : e ≡ e
data B : Set where
  _·_ : B → B → B
  e : B

cong : {X : Set} {Y : X → Set} {x y : X} (f : (a : X) → Y a) (p : x ≡ y)
     → PathP (λ i → Y (p i)) (f x) (f y)
cong f p i = f (p i)

test : (e · e) ≡ (e · e)
test = cong |}
        ^ section ^ " edge\n"
      in
      accepts ~bare:true ~options (source "(_· e)");
      accepts ~bare:true ~options (source "(e ·_)");
      accepts ~bare:true ~options (source "(λ a → a · e)");
      rejects ~bare:true ~options (source "(_· B.e)") "!=<";
      rejects ~bare:true ~options (source "(_· _)") "unsolved metavariable");
  it "should infer the path carrier after checking a dependent index" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source carrier index proof =
        Printf.sprintf
          {|module Demo where
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ; _,_)
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} _ = x
is : Nat → Set → Set
is 0 A = Σ A (λ p → (q : A) → p ≡ q)
is _ A = A
record H (n : Nat) (A : Set) : Set where
  no-eta-equality
  field get : A
wrap : {A : Set} → (n : Nat) → is n A → {k : Nat} → H (n + k) A
wrap 0 (p , _) .H.get = p
wrap (Agda.Builtin.Nat.suc _) p .H.get = p
f : {x y : %s} → H 0 (x ≡ y)
f = wrap %d (refl , λ _ → %s)
|}
          carrier index proof
      in
      accepts ~bare:true ~options (source "⊤" 0 "refl");
      rejects ~bare:true ~options (source "Nat" 0 "refl") "!=<";
      rejects ~bare:true ~options (source "⊤" 1 "refl") "!=<";
      rejects ~bare:true ~options (source "⊤" 0 "tt") "!=<";
      rejects ~bare:true ~options (source "⊤" 0 "_") "unsolved metavariable");
  it "should let the result select a path after a dependent index" (fun () ->
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let source carrier index body =
        Printf.sprintf
          {|module Demo where
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I; i0)

P : Nat → Set
P zero = Nat
P (suc n) = I → Nat
wrap : {A : Set} → (n : Nat) → ((x : A) → P n) → (x : A) → P n
wrap n k x = k x

test : (%s) → Nat
test = wrap %s λ p → %s
|}
          carrier index body
      in
      let path = "zero ≡ zero" in
      accepts ~bare:true ~options (source path "zero" "p i0");
      accepts ~bare:true ~options (source "Nat → Nat" "zero" "p zero");
      rejects ~bare:true ~options (source path "zero" "p zero") "Nat !=< I";
      rejects ~bare:true ~options (source path "(suc zero)" "p i0") "!=<";
      rejects ~bare:true ~options (source path "zero" "_")
        "unsolved metavariable");
  it "should use the result of composition to select the constructor" (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat)

data L : Set where
  pack : Nat → L

data R : Set where
  pack : Bool → R

compose : {A B C : Set} → (B → C) → (A → B) → A → C
compose f g x = f (g x)

make : (Nat → Nat) → Nat → %s
make g = compose pack g
|}
          result
      in
      accepts ~bare:true (source "L");
      rejects ~bare:true (source "R") "!=<")
