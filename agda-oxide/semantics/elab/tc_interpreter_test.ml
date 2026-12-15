let accepts, rejects = Source_cases.(accepts, rejects)
let run = Metaprograms_sources_test.run

let register it =
  it "should run tactics as pinned Agda does" (fun () ->
      (* Agda 2.8.0 accepts the same file. *)
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Maybe
open import Agda.Builtin.Unit
open import Agda.Builtin.Reflection

vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))

id : {A : Set} → A → A
id x = x

u1 : Nat
u1 = unquote (λ h → unify h (def (quote id) (vArg (lit (nat 1)) ∷ [])))
u1-ok : u1 ≡ 1
u1-ok = refl
u2 : Maybe Nat
u2 = unquote (λ h → unify h (con (quote just) (vArg (lit (nat 1)) ∷ [])))
u2-ok : u2 ≡ just 1
u2-ok = refl
u3 : Nat → Nat
u3 = unquote (λ h → unify h (lam visible (abs "x" (con (quote suc) (vArg (var 0 []) ∷ [])))))
u3-ok : u3 2 ≡ 3
u3-ok = refl
u4 : Set
u4 = unquote (λ h → unify h (pi (vArg (def (quote Nat) [])) (abs "_" (def (quote Nat) []))))
u4-ok : u4 ≡ (Nat → Nat)
u4-ok = refl
u5 : Nat
u5 = unquote (λ h → catchTC (bindTC (unify h (lit (nat 1))) (λ _ → typeError [])) (unify h (lit (nat 2))))
u5-ok : u5 ≡ 2
u5-ok = refl
u6 : Set₁
u6 = unquote (λ h → unify h (agda-sort (lit 0)))
u6-ok : u6 ≡ Set
u6-ok = refl
u7 : {A : Set} → A → A
u7 = unquote (λ h → unify h (lam visible (abs "x" (var 0 []))))
u8 : Nat
u8 = unquote (λ h → bindTC (returnTC 4) (λ n → unify h (lit (nat n))))
u8-ok : u8 ≡ 4
u8-ok = refl
|});
  it "should check the terms that a tactic unifies" (fun () ->
      rejects (run "unify h (lit (string \"three\"))") "!=<";
      rejects (run "unify h unknown") "unsolved";
      rejects (run "returnTC tt") "unsolved";
      rejects (run "unify h (var 0 [])") "a reflected variable is out of scope";
      rejects
        (run "unify h (def (quote zero) [])")
        "def applied to a constructor";
      rejects
        (run "unify h (con (quote ℕ) [])")
        "con applied to a name that is no constructor";
      rejects (run "unify (lit (nat 1)) (lit (nat 2))") "1 != 2")
