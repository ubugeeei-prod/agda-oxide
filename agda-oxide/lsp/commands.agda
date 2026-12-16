{-# OPTIONS --safe --without-K #-}

module commands where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of how a command reads the error of a changed source: replacing
-- a goal of [removed] bytes at [start] by [inserted] bytes shifts every
-- later offset, and mapping it back gives the offset in the checked
-- version. Errors inside the inserted text reject the change; the native
-- tests in lsp_interaction_test.ml check the replies. This model does not
-- prove the executable code.

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero b c = refl
+-assoc (suc a) b c rewrite +-assoc a b c = refl

+-minus : ∀ a b → (a + b) - a ≡ b
+-minus zero b = refl
+-minus (suc a) b = +-minus a b

-- An offset after the inserted text, in the changed source.
after : (start inserted k : Nat) → Nat
after start inserted k = (start + inserted) + k

-- Its offset in the checked version.
back : (start inserted removed offset : Nat) → Nat
back start inserted removed offset = (start + removed) + (offset - (start + inserted))

-- Mapping back an offset after the insertion recovers the same distance
-- past the replaced goal.
mapped : ∀ start inserted removed k →
         back start inserted removed (after start inserted k) ≡ (start + removed) + k
mapped start inserted removed k rewrite +-minus (start + inserted) k = refl

-- Replacing a goal by text of its own length keeps every later offset.
same-length : ∀ start length k →
              back start length length (after start length k) ≡ after start length k
same-length start length k = mapped start length length k
