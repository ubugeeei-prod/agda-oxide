{-# OPTIONS --safe --without-K #-}

module metas_erasure_names where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)

data ⊥ : Set where

True : Bool → Set
True true = ⊤
True false = ⊥

_×_ : Set → Set → Set
A × B = Σ A λ _ → B

-- A name is available at run time or erased. An application records whether
-- its argument is erased. [parameter] stands for the input of a definition.
data Term : Set where
  parameter : Term
  name : (live : Bool) → Term
  apply : (erased : Bool) → Term → Term → Term

-- Whether every run-time position is usable. [live] is the quantity of the
-- parameter.
Usable : (live : Bool) → Term → Set
Usable live parameter = True live
Usable _ (name live) = True live
Usable live (apply true f _) = Usable live f
Usable live (apply false f x) = Usable live f × Usable live x

-- Whether no erased name occurs at all. The test needs no types, so it reads
-- the arguments of every application alike.
AllLive : Term → Set
AllLive parameter = ⊥
AllLive (name live) = True live
AllLive (apply _ f x) = AllLive f × AllLive x

all-live-usable : ∀ t → AllLive t → Usable false t
all-live-usable (name _) live = live
all-live-usable (apply true f _) (live , _) = all-live-usable f live
all-live-usable (apply false f x) (live , live′) =
  all-live-usable f live , all-live-usable x live′

-- Unfold a call of a definition with the given body.
unfold : (body argument : Term) → Term
unfold parameter x = x
unfold (name live) _ = name live
unfold (apply erased f y) x = apply erased (unfold f x) (unfold y x)

-- A definition whose body passed its own check needs no second one at a call.
-- Only the argument of a run-time parameter has to be usable.
call-usable : ∀ live body argument → Usable live body →
              (True live → Usable false argument) →
              Usable false (unfold body argument)
call-usable _ parameter _ usable argument = argument usable
call-usable _ (name _) _ usable _ = usable
call-usable live (apply true f _) x usable argument =
  call-usable live f x usable argument
call-usable live (apply false f y) x (usable , usable′) argument =
  call-usable live f x usable argument , call-usable live y x usable′ argument

-- An erased name can also occur where it does no harm. The quick test leaves
-- such a term to the full check.
harmless : Term
harmless = apply true (name true) (name false)

harmless-usable : Usable false harmless
harmless-usable = tt

harmless-undecided : AllLive harmless → ⊥
harmless-undecided (_ , ())
