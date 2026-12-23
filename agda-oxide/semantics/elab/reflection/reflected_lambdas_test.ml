let accepts, rejects = Source_cases.(accepts, rejects)
let run = Metaprograms_sources_test.run

let register it =
  it "should resolve a tactic instance before a reflected absurd split"
    (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection

record Key (A : Set) : Set where
  field read : A → Nat
open Key {{...}}
instance
  kb : Key Bool
  kb .read _ = 0
  key : Key Nat
  key .read x = %s
twice : Nat → Nat
twice zero = zero
twice (suc n) = suc (suc (twice n))
use : {A : Set} {{_ : Key A}} (x : A) → (twice (read x) ≡ 0 → Nat) → Nat
use x f = 7

pattern vArg x = arg (arg-info visible (modality relevant quantity-ω)) x
macro
  probe : Term → TC ⊤
  probe h = unify h (def (quote use)
    (vArg (var 0 []) ∷ vArg (pat-lam (absurd-clause [] (vArg (absurd 0) ∷ []) ∷ []) []) ∷ []))
test : Nat → Nat
test n = probe
|}
          result
      in
      accepts ~bare:true (source "suc x");
      rejects ~bare:true (source "0") "constructor refl applies");
  it "should refuse pattern lambdas that it cannot compile" (fun () ->
      rejects
        (run "unify h (pat-lam (clause [] [] unknown ∷ []) [])")
        "unsupported: unquoting a pattern-matching lambda";
      rejects
        (run "unify h (pat-lam (absurd-clause [] (vArg (var 0) ∷ []) ∷ []) [])")
        "unsupported: unquoting a pattern-matching lambda";
      rejects
        (run
           "unify h (pat-lam (absurd-clause [] (vArg (absurd 0) ∷ []) ∷ []) \
            (vArg unknown ∷ []))")
        "unsupported: unquoting a pattern-matching lambda";
      rejects
        (run "unify h (pat-lam [] [])")
        "unsupported: unquoting a pattern-matching lambda")
