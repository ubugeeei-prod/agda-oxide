{-# OPTIONS --safe --without-K #-}

module quotation where

open import Agda.Builtin.Equality using (_≡_; refl)

-- Names keep their identity through copies and renamings, and a name shows
-- the fixity under which it was quoted.
module ReflectedFixity where
  open import Agda.Builtin.Reflection
    using (Name; primQNameFixity; fixity; left-assoc; right-assoc; non-assoc;
           related; unrelated)

  module Original where
    infixr 5 _⊖_
    _⊖_ : Set → Set → Set
    x ⊖ y = y

  open Original using () renaming (_⊖_ to infixl 8.5 _⊘_)
  module Copy = Original

  same-name : quote Original._⊖_ ≡ quote _⊘_
  same-name = refl

  renamed : primQNameFixity (quote _⊘_) ≡ fixity left-assoc (related 8.5)
  renamed = refl

  copied : primQNameFixity (quote Copy._⊖_) ≡ fixity right-assoc (related 5.0)
  copied = refl

  plain : primQNameFixity (quote Name) ≡ fixity non-assoc unrelated
  plain = refl
