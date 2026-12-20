let classes =
  {|
it : {A : Set} → {{A}} → A
it {{x}} = x

record Eq (A : Set) : Set where
  field eq : A → A → Bool

_==_ : {A : Set} {{_ : Eq A}} → A → A → Bool
_==_ {{e}} = Eq.eq e

_&&_ : Bool → Bool → Bool
false && _ = false
true && y = y

eqListBy : {A : Set} → {{Eq A}} → List A → List A → Bool
eqListBy [] [] = true
eqListBy (x ∷ xs) (y ∷ ys) = (x == y) && eqListBy xs ys
eqListBy _ _ = false

instance
  eqNat : Eq ℕ
  eqNat = record { eq = Agda.Builtin.Nat._==_ }
|}

let nested ?(decl = "instance") ?(target = "B") opening =
  Printf.sprintf
    {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Bool
record Identity (T : Set) : Set where
 constructor box
 field action : T → T
open Identity {{...}}
module Family (A : Set) where
 module At (B : Set) where
  %s
   chosen : Identity %s
   chosen = box (λ b → b)
open Family Bool
test : (B : Set) → B → B
test B x = run x
 where
  %s
  run : B → B
  run x = action x
|}
    decl target opening
