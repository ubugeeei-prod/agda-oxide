let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head operands" @@ fun it ->
  Head_macros_test.register it;
  it "should get a nested record domain from a polymorphic map's input"
    (fun () ->
      let options = "{-# OPTIONS --safe --erasure --without-K #-}\n" in
      let source directive binder result =
        Printf.sprintf
          {|
module Demo where
record Erased (@0 A : Set) : Set where
  no-eta-equality
  %s
  constructor [_]
  field @0 erased : A
record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field fst : A
        snd : B fst
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)
data F (@0 P : Set → Set) : Set₁ where
map : {@0 P Q : Set → Set} → (∀ {@0 A} → P A → Q A) → F P → F Q
map f ()
test : F (λ A → A × Erased A) → F (λ A → A)
test x = (map λ %s(s , [ prop ]) → %s) x
|}
          directive binder result
      in
      accepts ~bare:true ~options (source "pattern" "" "s");
      accepts ~bare:true ~options (source "pattern" "{A} " "s");
      rejects ~bare:true ~options
        (source "pattern" "" "prop")
        "Identifier prop is declared erased";
      rejects ~bare:true ~options (source "" "" "s") "a pattern binder needs");
  it
    "should obtain the instance domain for a map before applying its first \
     argument" (fun () ->
      let source argument =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat; zero)
infixr 2 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)
map : ∀ {A B : Set} {P : A → Set} {Q : B → Set} →
      (f : A → B) → (∀ {x} → P x → Q (f x)) →
      Σ A P → Σ B Q
map f g (x , y) = f x , g y
_∘_ : ∀ {A : Set} {B : A → Set} {C : {x : A} → B x → Set} →
      (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) →
      ((x : A) → C (g x))
f ∘ g = λ x → f (g x)
id : ∀ {A : Set} → A → A
id x = x
data I : Set where
  included : I
prev : Nat → (⦃ inc : I ⦄ → Nat) × Nat
prev n = (λ ⦃ inc ⦄ → n) , n
test : Nat → Nat × Nat
test = map (λ ok → ok ⦃ %s ⦄) id ∘ prev
|}
          argument
      in
      accepts ~bare:true (source "inc = included");
      rejects ~bare:true (source "inc = zero") "!=<";
      rejects ~bare:true (source "other = included") "is not a function type");
  it "should determine a pair pattern from the later equivalence" (fun () ->
      let check eval_mode middle field =
        let source =
          Printf.sprintf
            {|{-# OPTIONS --safe --without-K --hidden-argument-puns #-}
module Demo where
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat; zero)
infixr 4 _×_
infix 3 _⇔_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)
_⇔_ : Set → Set → Set
A ⇔ B = (A → B) × (B → A)
_∘⇔_ : {A B C : Set} → B ⇔ C → A ⇔ B → A ⇔ C
(f , g) ∘⇔ (h , k) = (λ a → f (h a)) , (λ c → k (g c))
data Alt : Set where
  _,_ : Nat → Nat → Alt
opaque
  prev : Nat ⇔ %s
  prev = (λ a → a , a) , (λ p → zero)
opaque
  test : Nat ⇔ (Nat × Nat)
  test = ((λ (y , z) → y , %s) , (λ (x , y) → x , y)) ∘⇔ prev
|}
            middle field
        in
        Check.run ~eval_mode ~path:"Demo.agda" (Source.of_string source)
      in
      List.iter
        (fun mode ->
          let run = check mode in
          let pair = "(Nat × Nat)" in
          ignore (Result.get_ok (run pair "z"));
          let wrong = Result.get_error (run pair "(λ a → a)") in
          Test.assert_eq ~expected:Check.Typing wrong.kind;
          Test.require
            (Test.contains wrong.message "a lambda cannot have the type Nat")
            wrong.message;
          let other = Result.get_error (run "Alt" "z") in
          Test.assert_eq ~expected:Check.Typing other.kind;
          Test.require
            (Test.contains other.message "pattern binder")
            other.message)
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should decide independence from an indexed call before expanding its tree"
    (fun () ->
      let source index =
        Printf.sprintf
          {|{-# OPTIONS --cubical --lossy-unification #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Cubical.Path using (_≡_)

data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  branch : (Nat → Tree) → Tree

grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = branch (λ _ → fork (grow n x) (grow n (suc x)))

data Ix {A : Set} (t : A) : Set where
  hit : Ix t

At : {A : Set} → A → Set
At t = Ix t

make : (x : Nat) → At %s
make x = hit

example : make 0 ≡ make 1
example i = make 0
|}
          index
      in
      List.iter
        (fun eval_mode ->
          let check index =
            Check.run ~eval_mode ~max_steps:3000 ~path:"Demo.agda"
              (Source.of_string (source index))
          in
          Test.require
            (Result.is_ok (check "(grow 12 0)"))
            "the result ignores the argument";
          let error = Result.get_error (check "x") in
          Test.assert_eq ~expected:Check.Typing error.kind;
          Test.require (Test.contains error.message "!=<") error.message)
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should keep a written implicit binder when comparing dependent functions"
    (fun () ->
      let source binder other =
        {|
open import Agda.Builtin.Equality using (_≡_)
Example : {A : Set} {B : A → Set} (f g : {x : A} → B x) → Set
Example f g = (λ {|}
        ^ binder ^ "} → f {x}) ≡ " ^ other ^ "\n"
      in
      accepts ~bare:true (source "@ω x" "g");
      accepts ~bare:true (source "x" "g");
      accepts ~bare:true (source "x" "(λ {x} → g {x})");
      rejects ~bare:true (source "@ω x" "(λ x → g {x})") "a lambda cannot have";
      rejects ~bare:true (source "@ω x" "Set") "!=<");
  let path_macro =
    {|{-# OPTIONS --safe --cubical #-}
module test where
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
open import Agda.Primitive.Cubical using (primTransp; i0)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([])
open import Agda.Builtin.Reflection using
  (Term; TC; def; lit; nat; bindTC; normalise; inferType; unify)
open import Agda.Builtin.Unit using (⊤; tt)

move : {x y : Nat} (P : Nat → Set) → x ≡ y → P x → P y
move P q z = primTransp (λ i → P (q i)) i0 z

zeroPath : 0 ≡ 0
zeroPath i = 0

inspect : Term → Term → TC ⊤
inspect (def _ _) h = unify h (def (quote zeroPath) [])
inspect _ h = unify h (lit (nat 0))

macro
  solve : ⊤ → Term → TC ⊤
  solve _ h = bindTC (inferType h) λ t → bindTC (normalise t) λ v → inspect v h
|}
  in
  it "should infer two indices before a function proof inspects its goal"
    (fun () ->
      let source endpoint =
        path_macro
        ^ {|
build : (A B : Set) → (Nat → A) → B → A
build A B proof b = proof 0

example : Nat → 0 ≡ |}
        ^ endpoint ^ {|
example = build _ _ λ _ → solve tt
|}
      in
      accepts ~bare:true (source "0");
      rejects ~bare:true (source "1") "0 0 !=< PathP");
  it "should settle the endpoints before a path macro inspects its goal"
    (fun () ->
      let source target =
        path_macro
        ^ {|
direct : (P : Nat → Set) → P 0 → P 0
direct P z = move P (solve tt) z

record Box : Set₁ where
  field carrier : Set
open Box using (carrier)

lift : (P : Nat → Box) {x y : Nat} → x ≡ y → carrier (P x) → carrier (P y)
lift P q z = primTransp (λ i → carrier (P (q i))) i0 z

boxed : (P : Nat → Box) → carrier (P 0) → carrier (P |}
        ^ target ^ {|)
boxed P z = lift P (solve tt) z
|}
      in
      accepts ~bare:true (source "0");
      rejects ~bare:true (source "1") "0 0 !=< PathP");
  it "should let an enclosing argument determine a substitution endpoint"
    (fun () ->
      let source index =
        path_macro
        ^ Printf.sprintf
            {|
module _ (P : Nat → Set) where
  join : {y : Nat} → P y → P y → P 0 → P 0
  join _ _ z = z

  example : P 0 → P %s → P 0
  example z o = join (move P (solve tt) z) o z
|}
            index
      in
      accepts ~bare:true (source "0");
      rejects ~bare:true (source "1") "0 0 !=< PathP");
  it "should infer the middle endpoint before an unparenthesized path macro"
    (fun () ->
      let source start operand =
        path_macro
        ^ Printf.sprintf
            {|
module _ (_∙_ : ∀ {x y z : Nat} → x ≡ y → y ≡ z → x ≡ z) where
  proof : %s ≡ 0
  proof = %s ∙ zeroPath
|}
            start operand
      in
      accepts ~bare:true (source "0" "(solve tt)");
      accepts ~bare:true (source "0" "solve tt");
      rejects ~bare:true (source "1" "solve tt") "0 0 !=< PathP");
  it "should resolve the instance in a path endpoint before reflection"
    (fun () ->
      let source target =
        path_macro
        ^ Printf.sprintf
            {|
open import Agda.Primitive using (Level)
record Point {ℓ : Level} (A : Set ℓ) : Set ℓ where
  field point : A
open Point {{...}}
instance
  p : Point Nat
  p .Point.point = 0

module _ (step : ∀ {ℓ} {A : Set ℓ} {y z : A} (x : A) → y ≡ z → x ≡ y → x ≡ z) where
  test : 0 ≡ %s
  test = step point zeroPath (solve tt)
|}
            target
      in
      accepts ~bare:true (source "0");
      rejects ~bare:true (source "1") "0 0 !=< PathP");
  it "should infer both endpoints before reflecting a composed transport"
    (fun () ->
      let source start target =
        path_macro
        ^ Printf.sprintf
            {|
compose : {A : Set} {B : A → Set} {C : (a : A) → B a → Set} →
    ({a : A} → (b : B a) → C a b) → (f : (a : A) → B a) → (a : A) → C a (f a)
compose g f x = g (f x)

module _ (P : Nat → Set) (f : Nat → P %s) where
  test : Nat → P %s
  test = compose (move P (solve tt)) f
|}
            start target
      in
      accepts ~bare:true (source "0" "0");
      rejects ~bare:true (source "0" "1") "0 0 !=< PathP";
      rejects ~bare:true (source "1" "0") "0 0 !=< PathP");
  it "should infer the second proof in a binary transport" (fun () ->
      let source target =
        path_macro
        ^ Printf.sprintf
            {|
move2 : {x y u v : Nat} (P : Nat → Nat → Set) →
        x ≡ y → u ≡ v → P x u → P y v
move2 P p q z = primTransp (λ i → P (p i) (q i)) i0 z

module _ (P : Nat → Nat → Set) (z : P 0 0) where
  test : P 0 %s
  test = move2 P zeroPath (solve tt) z
|}
            target
      in
      accepts ~bare:true (source "0");
      rejects ~bare:true (source "1") "0 0 !=< PathP");
  it "should check dependent congruence macros against both images" (fun () ->
      let source x y =
        path_macro
        ^ Printf.sprintf
            {|
mapPath2 : {B : Nat → Set} {C : (a : Nat) → B a → Set}
           {x y : Nat} (g : (a : Nat) → (b : B a) → C a b)
           (p : x ≡ y) {u : B x} {v : B y}
           (q : PathP (λ i → B (p i)) u v) →
           PathP (λ i → C (p i) (q i)) (g x u) (g y v)
mapPath2 g p q i = g (p i) (q i)

module _ (f : Nat → Nat → Nat) where
  test : f 0 0 ≡ f %s %s
  test = mapPath2 f (solve tt) (solve tt)
|}
            x y
      in
      accepts ~bare:true (source "0" "0");
      rejects ~bare:true (source "1" "0") "0 0 !=< PathP";
      rejects ~bare:true (source "0" "1") "0 0 !=< PathP");
  it "should infer the carrier of a mapped path before running the proof macro"
    (fun () ->
      let source target =
        path_macro
        ^ Printf.sprintf
            {|
mapPath : {A : Set} {B : A → Set} {x y : A} (g : (n : A) → B n)
          (p : x ≡ y) → PathP (λ i → B (p i)) (g x) (g y)
mapPath g p i = g (p i)

module _ (f : Nat → Nat) where
  test : f 0 ≡ f %s
  test = mapPath (λ n → f n) (solve tt)
|}
            target
      in
      accepts ~bare:true (source "0");
      rejects ~bare:true (source "1") "0 0 !=< PathP");
  it
    "should give a proof macro its product after the following map fixes the \
     carrier" (fun () ->
      let source carrier =
        Printf.sprintf
          {|{-# OPTIONS --cubical #-}
module test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
data Box (A : Set) : Set where
  box : A → Box A
f : {A : Set} → (Box A → Nat) → (Nat → A) → Nat
f k x = k (box (x zero))
proof : Box %s → Nat
proof _ = zero
open import Agda.Builtin.Sigma
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote proof ∷ []) (bindTC (inferType h) λ t →
    bindTC (reduce t) λ _ → unify h (def (quote proof) []))
result : Nat
result = f solve (λ x → x)
|}
          carrier
      in
      accepts ~bare:true (source "Nat");
      rejects ~bare:true (source "Bool") "Box Bool → Nat !=< Box Nat → Nat");
  it "should infer a lambda domain from the operand that follows it" (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat; zero)

data Box (A : Set) : Set where
  box : A → Box A

apply : {A B : Set} → (A → B) → Box A → B
apply f (box x) = f x

run : Box ({n : Nat} → Nat → Nat) → %s
run f = apply (λ g → g {zero} zero) f
|}
          result
      in
      accepts ~bare:true (source "Nat");
      rejects ~bare:true (source "Bool") "!=<");
  it "should check the proof argument before inferring a partial map" (fun () ->
      let source family result last =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

_$_ : {A : Set} {B : %s} → ((x : A) → %s) → (x : A) → %s
f $ x = f x

cong : {A B : Set} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
cong f refl = refl

data Tag : Nat → Nat → Nat → Set where
Env : Set
Env = {i : Nat} → (a b : Nat) → Tag i a b

law : {g h : Env} → _≡_ {A = Env} g h → g {zero} zero zero ≡ h {zero} zero zero
law p = cong (λ f → f _ %s) $ p
|}
          family result result last
      in
      let check family result =
        accepts ~bare:true (source family result "_");
        rejects ~bare:true (source family result "(suc zero)") "!=<"
      in
      check "A → Set" "B x";
      check "Set" "B");
  it
    "should check reflected pattern clauses after the result fixes their \
     nested domains" (fun () ->
      let source remaining result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality

data Box (A : Set) : Set where
  box : (A → Bool) → Box A
use : Box Bool → Bool
use (box f) = f true

choose : {B : Set} → Bool → (Bool → B) → B
choose b f = f b
v : {A : Set} → A → Arg A
v = arg (arg-info visible (modality relevant quantity-ω))

branch : Name → Term → Clause
branch b t = clause [] (v (con b []) ∷ []) t
inner : Term
inner = pat-lam (branch (quote true) (con (quote true) []) ∷ %s) []
packed : Term
packed = con (quote box) (v inner ∷ [])
outer : Term
outer = pat-lam (branch (quote true) packed ∷ branch (quote false) packed ∷ []) []

macro
  generate : Term → TC ⊤
  generate h = unify h (def (quote choose) (v (con (quote true) []) ∷ v outer ∷ []))
observed : Box Bool
observed = generate
law : use observed ≡ %s
law = refl
|}
          remaining result
      in
      let remaining = "branch (quote false) (con (quote false) []) ∷ []" in
      accepts ~bare:true (source remaining "true");
      rejects ~bare:true (source remaining "false")
        "true ≡ true !=< true ≡ false";
      rejects ~bare:true (source "[]" "true") "incomplete pattern matching")
