{-# OPTIONS --safe --without-K #-}

module binding_lookahead where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Token : Set where
  left right other : Token

data Scan : Set where
  unclosed : Scan
  rest : List Token → Scan

-- Skip to the parenthesis that closes [depth] open ones.
skip : Nat → List Token → Scan
skip zero tokens = rest tokens
skip (suc depth) [] = unclosed
skip (suc depth) (left ∷ tokens) = skip (suc (suc depth)) tokens
skip (suc depth) (right ∷ tokens) = skip depth tokens
skip (suc depth) (other ∷ tokens) = skip (suc depth) tokens

-- What parentheses may contain: tokens and closed groups.
data Balanced : Set where
  done : Balanced
  token : Balanced → Balanced
  group : Balanced → Balanced → Balanced

-- The tokens of a balanced text before the tokens that follow it.
before : Balanced → List Token → List Token
before done tokens = tokens
before (token more) tokens = other ∷ before more tokens
before (group inner more) tokens =
  left ∷ before inner (right ∷ before more tokens)

skip-balanced : ∀ depth text tokens →
  skip (suc depth) (before text tokens) ≡ skip (suc depth) tokens
skip-balanced depth done tokens = refl
skip-balanced depth (token more) tokens = skip-balanced depth more tokens
skip-balanced depth (group inner more) tokens
  rewrite skip-balanced (suc depth) inner (right ∷ before more tokens) =
  skip-balanced depth more tokens

-- The scan stops just after the parenthesis that closes its group, whatever
-- groups are inside.
closes-own-group : ∀ text tokens →
  skip 1 (before text (right ∷ tokens)) ≡ rest tokens
closes-own-group text tokens = skip-balanced zero text (right ∷ tokens)

never-closed : ∀ text → skip 1 (before text []) ≡ unclosed
never-closed text = skip-balanced zero text []
