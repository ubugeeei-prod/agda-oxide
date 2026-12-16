// The Agda file the screenshot scenes of vscode_screens.ts open: a few
// definitions and goals of every shape (empty, with contents, one that a
// refine changes), so that each scene has something to show.

export const screensDemo = `module Demo where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

infixl 6 _+_
_+_ : Nat → Nat → Nat
zero  + n = n
suc m + n = suc (m + n)

infix 4 _≡_
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

-- The goals to fill.

+-identity : (n : Nat) → n + zero ≡ n
+-identity zero    = ?
+-identity (suc n) = {! cong suc ? !}

double : Nat → Nat
double n = {! n !}

+-comm : (m n : Nat) → m + n ≡ n + m
+-comm m n = ?

three : Nat
three = suc (suc (suc zero))
`;
