let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "extended lambdas" @@ fun it ->
  it
    "should preserve pattern lambda row order, telescopes and de Bruijn indices"
    (fun () ->
      let source name variable body absurd =
        Printf.sprintf
          {|
{-# OPTIONS --safe #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using
  (Arg; arg; arg-info; visible; modality; relevant; quantity-ω;
   Term; Pattern; con; def; var; pat-lam; clause; absurd-clause; absurd; pi; abs)
data Empty : Set where
v : {A : Set} → A → Arg A
v = arg (arg-info visible (modality relevant quantity-ω))

keep : (A : Set) → A → A
keep A x = x

p : quoteTerm (keep (Nat → Nat) (λ { (suc k) → k ; zero → zero })) ≡
    def (quote keep)
      (v (pi (v (def (quote Nat) [])) (abs "_" (def (quote Nat) []))) ∷
       v (pat-lam
         (clause (("%s" , v (def (quote Nat) [])) ∷ [])
           (v (con (quote suc) (v (var %d) ∷ [])) ∷ []) (var %d []) ∷
          clause [] (v (con (quote zero) []) ∷ []) (con (quote zero) []) ∷ [])
         []) ∷ [])
p = refl

q : quoteTerm (keep (Empty → Nat) (λ ())) ≡
    def (quote keep)
      (v (pi (v (def (quote Empty) [])) (abs "_" (def (quote Nat) []))) ∷
       v (pat-lam
         (absurd-clause (("()" , v (def (quote Empty) [])) ∷ [])
           (v (absurd %d) ∷ []) ∷ []) []) ∷ [])
q = refl
|}
          name variable body absurd
      in
      accepts ~bare:true (source "k" 0 0 0);
      rejects ~bare:true (source "n" 0 0 0) "!=<";
      rejects ~bare:true (source "k" 1 0 0) "!=<";
      rejects ~bare:true (source "k" 0 1 0) "!=<";
      rejects ~bare:true (source "k" 0 0 1) "!=<")
