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
