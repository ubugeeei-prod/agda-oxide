{-# OPTIONS --safe --without-K #-}

module token_kinds where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

data Kind : Set where
  name keyword decimal string character whitespace newline bom
    line-comment block-comment pragma hole underscore left-paren
    right-paren left-brace right-brace dot semicolon at colon equals
    arrow lambda for-all bar invalid end left-instance right-instance
    natural negative exponent markup-open markup-close markup-text
    tag-open end-tag-open tag-close self-close : Kind

-- A stored byte has seven bits for the kind and one that marks trivia.
code : Kind → ℕ
code name = 0
code keyword = 1
code decimal = 2
code string = 3
code character = 4
code whitespace = 5
code newline = 6
code bom = 7
code line-comment = 8
code block-comment = 9
code pragma = 10
code hole = 11
code underscore = 12
code left-paren = 13
code right-paren = 14
code left-brace = 15
code right-brace = 16
code dot = 17
code semicolon = 18
code at = 19
code colon = 20
code equals = 21
code arrow = 22
code lambda = 23
code for-all = 24
code bar = 25
code invalid = 26
code end = 27
code left-instance = 28
code right-instance = 29
code natural = 30
code negative = 31
code exponent = 32
code markup-open = 33
code markup-close = 34
code markup-text = 35
code tag-open = 36
code end-tag-open = 37
code tag-close = 38
code self-close = 39

-- The kinds in the order of their codes.
kinds : List Kind
kinds =
  name ∷ keyword ∷ decimal ∷ string ∷ character ∷ whitespace ∷ newline ∷
  bom ∷ line-comment ∷ block-comment ∷ pragma ∷ hole ∷ underscore ∷
  left-paren ∷ right-paren ∷ left-brace ∷ right-brace ∷ dot ∷ semicolon ∷
  at ∷ colon ∷ equals ∷ arrow ∷ lambda ∷ for-all ∷ bar ∷ invalid ∷ end ∷
  left-instance ∷ right-instance ∷ natural ∷ negative ∷ exponent ∷
  markup-open ∷ markup-close ∷ markup-text ∷ tag-open ∷ end-tag-open ∷
  tag-close ∷ self-close ∷ []

-- Any other byte reads as the end.
lookup : List Kind → ℕ → Kind
lookup [] _ = end
lookup (kind ∷ _) zero = kind
lookup (_ ∷ rest) (suc index) = lookup rest index

decode : ℕ → Kind
decode = lookup kinds

-- No two kinds share a code.
round-trip : ∀ kind → decode (code kind) ≡ kind
round-trip name = refl
round-trip keyword = refl
round-trip decimal = refl
round-trip string = refl
round-trip character = refl
round-trip whitespace = refl
round-trip newline = refl
round-trip bom = refl
round-trip line-comment = refl
round-trip block-comment = refl
round-trip pragma = refl
round-trip hole = refl
round-trip underscore = refl
round-trip left-paren = refl
round-trip right-paren = refl
round-trip left-brace = refl
round-trip right-brace = refl
round-trip dot = refl
round-trip semicolon = refl
round-trip at = refl
round-trip colon = refl
round-trip equals = refl
round-trip arrow = refl
round-trip lambda = refl
round-trip for-all = refl
round-trip bar = refl
round-trip invalid = refl
round-trip end = refl
round-trip left-instance = refl
round-trip right-instance = refl
round-trip natural = refl
round-trip negative = refl
round-trip exponent = refl
round-trip markup-open = refl
round-trip markup-close = refl
round-trip markup-text = refl
round-trip tag-open = refl
round-trip end-tag-open = refl
round-trip tag-close = refl
round-trip self-close = refl

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl same = same

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

injective : ∀ {left right} → code left ≡ code right → left ≡ right
injective {left} {right} same =
  trans (sym (round-trip left)) (trans (cong decode same) (round-trip right))
