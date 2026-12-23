let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it
    "should keep recursive edges in ordinary solved arguments beside an \
     instance" (fun () ->
      let source options argument =
        Printf.sprintf
          {|{-# OPTIONS --safe%s #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
record Step : Set where
  field next : Nat → Nat
open Step ⦃ ... ⦄ using (next)
instance
  identity : Step
  identity .Step.next n = n
data Box : Nat → Set where
  box : (n : Nat) → Box n
peek : {n : Nat} → Box n → Nat
peek {n} _ = n
mutual
  f : Nat → Nat
  f zero = zero
  f (suc n) = peek (box (next (g n)))
  g : Nat → Nat
  g n = peek (box (next (f (%s))))
|}
          options argument
      in
      let check options =
        accepts ~bare:true (source options "n");
        rejects ~bare:true (source options "suc n")
          "termination checking failed for f"
      in
      check "";
      check " --lossy-unification")
