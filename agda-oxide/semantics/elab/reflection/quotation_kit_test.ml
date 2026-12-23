let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "quotation kit" @@ fun it ->
  it "should reduce a datatype without exposing its section prefix" (fun () ->
      let source n =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
module Outer (A : Set) (n : Nat) where
  data F : Nat → Set where
    here : F n
  pick : Term → Term → TC ⊤
  pick h (def (quote F) (arg _ x ∷ [])) = unify h x
  pick _ _ = typeError []
  answer : Nat
  answer = unquote λ h → bindTC (getType (quote here)) λ t → bindTC (reduce t) (pick h)
law : Outer.answer Nat 2 ≡ %d
law = refl
|}
          n
      in
      accepts ~bare:true (source 2);
      rejects ~bare:true (source 3) "!=<");
  it "should keep a dotted fresh name in its generating section" (fun () ->
      let source type_ spine result =
        Printf.sprintf
          {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Equality
vis : ∀ {A : Set} → A → Arg A
vis = arg (arg-info visible (modality relevant quantity-ω))
module Outer (n : Nat) where
  unquoteDecl out =
    bindTC (freshName "Outer.aux") λ helper →
    bindTC (declareDef (vis helper) (quoteTerm Nat)) λ _ →
    bindTC (%s) λ ty →
    bindTC (declareDef (vis out) ty) λ _ →
    bindTC (defineFun out (clause [] [] (def helper %s) ∷ [])) λ _ →
    defineFun helper (clause [] [] (var 0 []) ∷ [])
law : Outer.out 2 ≡ %s
law = refl
|}
          type_ spine result
      in
      let direct = source "returnTC (quoteTerm Nat)" in
      accepts ~bare:true (direct "[]" "2");
      accepts ~bare:true (source "getType helper" "[]" "2");
      rejects ~bare:true (direct "[]" "3") "!=<";
      rejects ~bare:true
        (direct "(vis (lit (nat 0)) ∷ [])" "0")
        "Nat is not a function type");
  it "should specialize member types only inside their enclosing module"
    (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection using
  (Term; TC; getType; bindTC; unify; pi; arg; abs; var)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([])
open import Agda.Builtin.Unit using (⊤)

inspect : Term → Term → TC ⊤
inspect (pi _ (abs _ (pi (arg _ (var 1 [])) _))) h = unify h (quoteTerm zero)
inspect (pi _ (abs _ (pi _ (abs _ (var 2 []))))) h = unify h (quoteTerm zero)
inspect _ h = unify h (quoteTerm (suc zero))

module _ (A : Set) where
  record R (B : Set) : Set where
    constructor mk
    field x : A

  ctor proj : Nat
  ctor = unquote λ h → bindTC (getType (quote mk)) λ t → inspect t h
  proj = unquote λ h → bindTC (getType (quote R.x)) λ t → inspect t h
  c : ctor ≡ zero
  c = refl
  p : proj ≡ zero
  p = refl

module _ (D : Set) where
  other : Nat
  other = unquote λ h → bindTC (getType (quote mk)) λ t → inspect t h
  outside : other ≡ suc zero
  outside = refl
|});
  it "should supply only the enclosing parameters across anonymous siblings"
    (fun () ->
      let source args =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection using
  (Arg; arg; arg-info; visible; modality; relevant; quantity-ω; def; var; unify)

v : {A : Set} → A → Arg A
v = arg (arg-info visible (modality relevant quantity-ω))

module _ (n : Nat) where
  pick : Nat → Nat
  pick _ = n
  local : quoteTerm (pick n) ≡ def (quote pick) (v (var 0 []) ∷ [])
  local = refl

module _ (m : Nat) where
  other : quoteTerm (pick m m) ≡ def (quote pick) (%s)
  other = refl
  x : Nat
  x = unquote (λ h → unify h (def (quote pick) (%s)))
  p : x ≡ m
  p = refl
|}
          args args
      in
      accepts ~bare:true (source "v (var 0 []) ∷ v (var 0 []) ∷ []");
      rejects ~bare:true (source "v (var 0 []) ∷ []") "!=<");
  it "should reflect redexes, sorts, literals, and binder information"
    (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Char
open import Agda.Builtin.Reflection
open import Agda.Primitive

info : Visibility → Relevance → ArgInfo
info v r = arg-info v (modality r quantity-ω)

q1 : quoteTerm ((λ (x : Nat) → x) 1) ≡ lit (nat 1)
q1 = refl
q2 : quoteTerm Setω ≡ agda-sort (inf 0)
q2 = refl
q3 : (ℓ : Level) → quoteTerm (Set ℓ) ≡ agda-sort (set (var 0 []))
q3 ℓ = refl
q4 : quoteTerm 'a' ≡ lit (char 'a')
q4 = refl
q5 : quoteTerm (λ {{x : Nat}} → x) ≡ lam instance′ (abs "x" (var 0 []))
q5 = refl
q6 : quoteTerm (.(x : Nat) → Nat) ≡ pi (arg (info visible irrelevant) (def (quote Nat) [])) (abs "x" (def (quote Nat) []))
q6 = refl
q7 : quoteTerm (Set₁) ≡ agda-sort (lit 1)
q7 = refl
q8 : quoteTerm (λ (f : Nat → Nat) (x : Nat) → f (f x)) ≡ lam visible (abs "f" (lam visible (abs "x" (var 1 (arg (info visible relevant) (var 1 (arg (info visible relevant) (var 0 []) ∷ [])) ∷ [])))))
q8 = refl
|});
  it "should reflect the quantity of an erased binder" (fun () ->
      accepts ~options:"{-# OPTIONS --erasure #-}\n"
        "open import Agda.Builtin.Reflection\n\
         e : quoteTerm ((@0 x : ℕ) → ℕ) ≡ pi (arg (arg-info visible (modality \
         relevant quantity-0)) (def (quote ℕ) [])) (abs \"x\" (def (quote ℕ) \
         []))\n\
         e = refl\n");
  it "should keep imported arguments under a shared module name prefix"
    (fun () ->
      let modules =
        [
          ( "Parent",
            {|{-# OPTIONS --safe #-}
open import Agda.Builtin.Nat using (Nat)
module Parent (n : Nat) where

get : Nat
get = n
|}
          );
        ]
      in
      let source arity rhs =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
open import Agda.Builtin.Nat using (Nat)
module Parent.Child (n : Nat) where
import Parent
open import Agda.Builtin.Reflection using (Term; def; arg; var; TC; unify; bindTC; inferType)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)

count : Term → Nat
count (def (quote Parent.get) (arg _ (var 0 []) ∷ [])) = 1
count (def (quote Parent.get) []) = 0
count _ = 2

arity : count (quoteTerm (Parent.get n)) ≡ %d
arity = refl

macro
  replay : Term → Term → TC ⊤
  replay t h = bindTC (inferType t) λ _ → unify h t

test : replay (Parent.get 3) ≡ %s
test = refl
|}
          arity rhs
      in
      accepts ~bare:true ~modules (source 1 "3");
      rejects ~bare:true ~modules (source 0 "3") "!=<";
      rejects ~bare:true ~modules (source 1 "n") "!=<";
      let missing =
        source 1 "3"
        ^ {|
macro
  missing : Term → TC ⊤
  missing h = unify h (def (quote Parent.get) [])

value : Nat
value = missing
|}
      in
      rejects ~bare:true ~modules missing "!=<");
  it "should leave out the parameters of the enclosing module" (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection

vArg hArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))
hArg = arg (arg-info hidden (modality relevant quantity-ω))

module M (A : Set) where
  f : A → A
  f x = x
  data D : Set where
    c : A → D
  record R : Set where
    field fld : A
  open R
  t : quoteTerm f ≡ def (quote f) []
  t = refl
  t2 : (a : A) → quoteTerm (c a) ≡ con (quote c) (vArg (var 0 []) ∷ [])
  t2 a = refl
  t3 : (r : R) → quoteTerm (fld r) ≡ def (quote fld) (vArg (var 0 []) ∷ [])
  t3 r = refl

module N (B : Set) where
  u : quoteTerm (M.f B) ≡ def (quote M.f) (vArg (var 0 []) ∷ [])
  u = refl
  u2 : (b : B) → quoteTerm (M.c {B} b) ≡ con (quote M.c) (hArg unknown ∷ vArg (var 0 []) ∷ [])
  u2 b = refl
|})
