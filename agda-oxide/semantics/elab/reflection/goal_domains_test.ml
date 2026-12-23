let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "goal domains" @@ fun it ->
  it "should keep the excluded family when reducing a product notation field"
    (fun () ->
      let source name =
        Printf.sprintf
          {|{-# OPTIONS --cubical #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Bool using (false; true)
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
record Arrow : Set₁ where
  field arr : (A : Set) → (A → Set) → Set
open Arrow
make : (A : Set) → (A → Set) → Set
make A B = (x : A) → B x
F : Nat → Set
F _ = Nat
use : {A : Set} → arr (record { arr = make }) A (λ n → F zero) → (Nat → A) → Nat
use f g = f (g zero)
proof : (n : Nat) → F n
proof n = n
observe : Term → Term → TC ⊤
observe h (pi _ (abs _ (def f _))) with primQNameEquality f (quote %s)
... | true = unify h (def (quote proof) [])
... | false = typeError (strErr "unexpected family" ∷ [])
observe _ _ = typeError (strErr "unexpected family" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote F ∷ []) (bindTC (inferType h) λ t →
    bindTC (reduce t) (observe h))
result : Nat
result = use solve (λ x → x)
|}
          name
      in
      accepts ~bare:true (source "F");
      rejects ~bare:true (source "make") "unexpected family");
  it "should expose the original field under an applied module in a path goal"
    (fun () ->
      let source field =
        {|{-# OPTIONS --cubical #-}
module test where
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (false)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Reflection using
  (Term; TC; typeError; strErr; def; arg; unify; inferType; reduce; bindTC; withReduceDefs)

record R (A : Set) : Set where
  field op other : A → A

refl : {n : Nat} → n ≡ n
refl {n} i = n

inspect : Term → Term → TC ⊤
inspect (def (quote PathP) (_ ∷ _ ∷ arg _ (def (quote R.|}
        ^ field
        ^ {|) (_ ∷ _ ∷ _ ∷ [])) ∷ _ ∷ [])) h =
  unify h (def (quote refl) [])
inspect _ _ = typeError (strErr "wrong field" ∷ [])

macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote R.op ∷ []) (
    bindTC (inferType h) λ t → bindTC (reduce t) λ v → inspect v h)

module _ (r : R Nat) where
  open module X = R r
  test : {x : Nat} → op x ≡ op x
  test = solve
|}
      in
      accepts ~bare:true (source "op");
      rejects ~bare:true (source "other") "wrong field");
  it "should preserve a written endpoint while solving a path relation"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let prelude =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
record Comp (P Q R : Bool → Bool → Set) : Set where
  field comp : ∀ {x y z} → P x y → Q y z → R x z
postulate
  join : Comp _≡_ _≡_ _≡_
instance
  paths : Comp _≡_ _≡_ _≡_
  paths = join
step : ∀ {P Q R} ⦃ c : Comp P Q R ⦄ (x : Bool) {y z} → P x y → Q y z → R x z
step ⦃ c ⦄ x p q = Comp.comp c p q
done : (x : Bool) → x ≡ x
done x i = x
mark : Bool → Bool
mark b = b
{-# NOINLINE mark #-}
macro
  inspect : Bool → Term → TC ⊤
  inspect b h = bindTC (inferType h) λ where
    (def _ (_ ∷ _ ∷ arg _ (def n _) ∷ _)) → bindTC (quoteTC (done b)) (unify h)
    (meta m _) → blockOnMeta m
    _ → typeError []
|}
      in
      let source nested point =
        prelude ^ {|goal : true ≡ true
goal = |}
        ^ (if nested then "step true (done true) " else "")
        ^ "(step (mark true) (inspect " ^ point ^ ") (done true))\n"
      in
      let check nested =
        accepts ~bare:true ~options (source nested "true");
        rejects ~bare:true ~options (source nested "false")
          "false false !=< PathP"
      in
      check false;
      check true;
      let split point =
        prelude
        ^ {|
goal : Bool → true ≡ true
goal true = step (mark yes) (inspect |}
        ^ point
        ^ {|) (done true)
  where
    yes : Bool
    yes = true
goal false = done true
|}
      in
      accepts ~bare:true ~options (split "true");
      rejects ~bare:true ~options (split "false") "false false !=< PathP");
  it "should expose only the available arguments of an excluded goal" (fun () ->
      let source action tail =
        {|
module test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
T : Nat → Set → Set
T n A = Nat
inspect : Term → Term → TC ⊤
inspect (def (quote T) (arg _ n ∷ arg _ _ ∷ [])) h = unify h n
inspect _ h = typeError []
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote T ∷ [])
    (bindTC (inferType h) λ ty → bindTC (reduce ty) λ t →
      |}
        ^ action ^ ")\n" ^ tail
      in
      let use = "catchTC (typeError (termErr t ∷ [])) (inspect t h)" in
      let call =
        {|
give : {A : Set} (n : Nat) → T n A → A → Nat
give n m _ = m
test : (n : Nat) → Nat
test n = give n solve zero
|}
      in
      accepts ~bare:true (source use (call ^ "ok : test 3 ≡ 3\nok = refl\n"));
      rejects ~bare:true
        (source use (call ^ "bad : test 3 ≡ 4\nbad = refl\n"))
        "!=";
      rejects ~bare:true
        (source "typeError (termErr t ∷ [])" call)
        "an error that shows a term once a reflection is withheld";
      rejects ~bare:true
        (source "inspect t h"
           {|
give : {A : Set} (n : Nat) → T n A → Nat
give n m = m
test : (n : Nat) → Nat
test n = give n solve
|})
        "unsolved metavariable");
  it "should preserve the written parameter in a restricted field goal"
    (fun () ->
      let source range =
        {|
module test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
record Pack (A : Set) : Set where
  constructor pack
  field out : A
T : Nat → Set
T n = Nat
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote T ∷ [])
    (bindTC (inferType h) λ ty → bindTC (reduce ty) λ where
      (pi _ (abs _ (def (quote T) (_ ∷ [])))) →
        unify h (lam visible (abs "x" (var 0 [])))
      _ → typeError (strErr "wrong domain" ∷ []))
module _ (n : Nat) where
  test : Pack (Nat → |}
        ^ range ^ {|)
  test = pack solve
|}
      in
      accepts ~bare:true (source "T n");
      rejects ~bare:true (source "Nat") "wrong domain");
  it "should infer the index of a projected family application" (fun () ->
      let source result =
        {|
module test where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
record Box (n : Nat) : Set₁ where
  field carrier : Set
macro
  inspect : Set → Term → TC ⊤
  inspect A h = bindTC (quoteTC A) λ t → bindTC (reduce t) λ where
    (def (quote Box.carrier) (_ ∷ arg _ x ∷ [])) → bindTC (inferType x) λ ty →
      bindTC (reduce ty) λ where
        (def (quote Box) (arg _ k ∷ [])) → unify h k
        _ → typeError (strErr "wrong type" ∷ [])
    _ → typeError (strErr "unexpected projection" ∷ [])
test : (f : (n : Nat) → Box n) → Nat → Nat
test f n = inspect (Box.carrier (f n))
ok : (f : (n : Nat) → Box n) → test f 7 ≡ |}
        ^ result ^ {|
ok f = refl
|}
      in
      accepts ~bare:true (source "7");
      rejects ~bare:true (source "8") "!=")
