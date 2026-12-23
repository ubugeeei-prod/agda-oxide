let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "term quotation" @@ fun it ->
  it "should pass a reflected polymorphic variable at its full type" (fun () ->
      let source result =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection

apply : ({X : Set} → X → X) → Nat
apply f = f zero

test : ({Y : Set} → Y → |}
        ^ result
        ^ {|) → Nat
test f = unquote λ h → unify h (def (quote apply)
  (arg (arg-info visible (modality relevant quantity-ω)) (var 0 []) ∷ []))
|}
      in
      accepts ~bare:true (source "Y");
      rejects ~bare:true (source "Nat") "!=");
  it "should use a hidden record parameter to quote the applied field's binders"
    (fun () ->
      let source binder =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection using
  (Term; var; def; Arg; modality; relevant; quantity-ω; arg; arg-info;
   hidden; visible; unknown)
open import Agda.Builtin.Equality using (_≡_; refl)
record Box (A : Set) : Set where
  field pick : A
h v : Term → Arg Term
h = arg (arg-info hidden (modality relevant quantity-ω))
v = arg (arg-info visible (modality relevant quantity-ω))

p : (b : Box ({n : Nat} → Nat → Nat)) (x : Nat) →
  quoteTerm (Box.pick b {x} x) ≡
  def (quote Box.pick) (h unknown ∷ v (var 1 []) ∷ %s (var 0 []) ∷ v (var 0 []) ∷ [])
p b x = refl
|}
          binder
      in
      accepts ~bare:true (source "h");
      rejects ~bare:true (source "v") "!=<");
  it
    "should retain hidden arguments of a projected function after normalisation"
    (fun () ->
      let source visibility =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection using
  (Term; TC; def; con; arg; arg-info; hidden; visible; unknown; unify;
   typeError; strErr; bindTC; inferType; normalise)

record Box (A : Set) : Set where
  field pick : A
data Tag : Nat → Set where
  ok : {x : Nat} → Tag x

inspect : Term → Term → TC ⊤
inspect (def (quote Tag) (arg _
          (def (quote Box.pick)
            (arg (arg-info hidden _) unknown ∷ arg (arg-info visible _) _ ∷
             arg (arg-info %s _) _ ∷ arg (arg-info visible _) _ ∷ [])) ∷ [])) h =
  unify h (con (quote ok) [])
inspect _ h = typeError (strErr "wrong visibility" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ t → bindTC (normalise t) (λ v → inspect v h))

p : (b : Box ({n : Nat} → Nat → Nat)) (x : Nat) → Tag (Box.pick b {x} x)
p b x = probe
|}
          visibility
      in
      accepts ~bare:true (source "hidden");
      rejects ~bare:true (source "visible") "wrong visibility");
  it "should reflect terms as pinned Agda does" (fun () ->
      (* Each equation was checked with Agda 2.8.0. *)
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Maybe
open import Agda.Builtin.Sigma
open import Agda.Builtin.String
open import Agda.Builtin.Reflection
open import Agda.Primitive

info : Visibility → ArgInfo
info v = arg-info v (modality relevant quantity-ω)
vArg hArg : {A : Set} → A → Arg A
vArg = arg (info visible)
hArg = arg (info hidden)

id : {A : Set} → A → A
id x = x

p1 : quoteTerm (λ {A : Set} (x : A) → x) ≡ lam hidden (abs "A" (lam visible (abs "x" (var 0 []))))
p1 = refl
p2 : quoteTerm (just 1) ≡ con (quote just) (hArg unknown ∷ hArg unknown ∷ vArg (lit (nat 1)) ∷ [])
p2 = refl
p3 : quoteTerm (Nat → Nat) ≡ pi (vArg (def (quote Nat) [])) (abs "_" (def (quote Nat) []))
p3 = refl
p4 : quoteTerm Set ≡ agda-sort (lit 0)
p4 = refl
p5 : quoteTerm (λ (p : Σ Nat (λ _ → Nat)) → fst p) ≡ lam visible (abs "p" (def (quote fst) (hArg unknown ∷ hArg unknown ∷ hArg unknown ∷ hArg unknown ∷ vArg (var 0 []) ∷ [])))
p5 = refl
p6 : quoteTerm (λ (x : Nat) → suc x) ≡ con (quote suc) []
p6 = refl
p7 : quoteTerm (id 1) ≡ def (quote id) (hArg (def (quote Nat) []) ∷ vArg (lit (nat 1)) ∷ [])
p7 = refl
p8 : quoteTerm "a" ≡ lit (string "a")
p8 = refl
p9 : (n : Nat) → quoteTerm n ≡ var 0 []
p9 n = refl
p10 : quoteTerm (quote Nat) ≡ lit (name (quote Nat))
p10 = refl
p11 : quoteTerm ((x : Nat) → x ≡ x) ≡ pi (vArg (def (quote Nat) [])) (abs "x" (def (quote _≡_) (hArg (def (quote lzero) []) ∷ hArg (def (quote Nat) []) ∷ vArg (var 0 []) ∷ vArg (var 0 []) ∷ [])))
p11 = refl
|});
  it "should refuse what it cannot reflect" (fun () ->
      let reflection = "open import Agda.Builtin.Reflection\n" in
      rejects
        (reflection ^ "t : Term\nt = quoteTerm _\n")
        "unsupported: quoteTerm of a term with unsolved metavariables";
      rejects "x : ℕ\nx = quoteTerm zero\n" "builtin (Agda.Builtin.Reflection)";
      (* The result is a term, not a function. *)
      rejects (reflection ^ "t : Term\nt = quoteTerm zero zero\n") "")
