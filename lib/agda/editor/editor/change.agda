{-# OPTIONS --safe --without-K #-}

-- The change algebra, on the list model of a text.
--
-- An edit replaces the text `removed` at offset `at` by `inserted`. It
-- carries the text it removes, so it can be inverted without the document.
-- A change is a sequence of edits applied in order. Composition is
-- concatenation, inversion reverses the sequence and swaps removed and
-- inserted text, and positions map through a change with a bias.
--
-- The representation is index-based, as operational transformation and
-- Eg-walker's event graph use: it needs no identifiers per character.
module editor.change where

open import Agda.Builtin.Equality using (_≡_; refl)
open import prelude.bool using (Bool; true; false)
open import prelude.decidable using (Dec; yes; no; DecEq)
open import prelude.equality using (sym; trans; cong; cong₂)
open import prelude.list using (List; []; _∷_; _++_; take; drop; length; map; ++-assoc; length-++)
open import prelude.logic using (⊥)
open import prelude.maybe using (Maybe; just; nothing; _>>=_)
open import prelude.nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _<ᵇ_; _≤ᵇ_; _==ℕ_; ≤⇒≤ᵇ)
open import editor.list_facts
  using (≤ᵇ-true; ≤ᵇ-false; length-take; take-++ˡ; drop-++ˡ; take-++-drop; ++-[]; _∙_)

----------------------------------------------------------------------
-- Edits and changes

record Edit (A : Set) : Set where
  constructor edit
  field
    at : ℕ
    removed : List A
    inserted : List A

Change : Set → Set
Change A = List (Edit A)

-- Positions inside or at the end of a replaced range map to its start
-- (`before`) or to the end of the inserted text (`after`).
data Bias : Set where
  before after : Bias

module _ {A : Set} where

  invert₁ : Edit A → Edit A
  invert₁ (edit i r s) = edit i s r

  -- Undo the change: the inverses in the opposite order.
  invert : Change A → Change A
  invert [] = []
  invert (e ∷ c) = invert c ++ (invert₁ e ∷ [])

  -- Do one change, then the other.
  _∙ᶜ_ : Change A → Change A → Change A
  c ∙ᶜ d = c ++ d

  ----------------------------------------------------------------------
  -- Mapping positions

  map-pos₁ : Bias → Edit A → ℕ → ℕ
  map-pos₁ b (edit i r s) p with p <ᵇ i
  ... | true = p
  ... | false with i + length r <ᵇ p
  ...   | true = (p ∸ length r) + length s
  ...   | false = settle b
    where
    settle : Bias → ℕ
    settle before = i
    settle after = i + length s

  map-pos : Bias → Change A → ℕ → ℕ
  map-pos b [] p = p
  map-pos b (e ∷ c) p = map-pos b c (map-pos₁ b e p)

module applying {A : Set} (_≟_ : DecEq A) where

  -- The rest of `ys` after the prefix `xs`, if `xs` is a prefix.
  strip : List A → List A → Maybe (List A)
  strip [] ys = just ys
  strip (x ∷ xs) [] = nothing
  strip (x ∷ xs) (y ∷ ys) with x ≟ y
  ... | yes _ = strip xs ys
  ... | no _ = nothing

  private
    splice : List A → List A → Maybe (List A) → Maybe (List A)
    splice front s (just rest) = just (front ++ s ++ rest)
    splice front s nothing = nothing

  -- An edit applies when its offset is within the text and the text there
  -- is what it removes.
  apply₁ : Edit A → List A → Maybe (List A)
  apply₁ (edit i r s) t with i ≤ᵇ length t
  ... | true = splice (take i t) s (strip r (drop i t))
  ... | false = nothing

  apply : Change A → List A → Maybe (List A)
  apply [] t = just t
  apply (e ∷ c) t = apply₁ e t >>= apply c

  ----------------------------------------------------------------------
  -- Laws

  -- A triple of a witness and two facts about it.
  record Σ′ (X : Set) (P Q : X → Set) : Set where
    constructor _,_,_
    field
      witness : X
      first : P witness
      second : Q witness

  private
    strip-sound : ∀ xs ys rest → strip xs ys ≡ just rest → ys ≡ xs ++ rest
    strip-sound [] ys rest refl = refl
    strip-sound (x ∷ xs) [] rest ()
    strip-sound (x ∷ xs) (y ∷ ys) rest p with x ≟ y
    ... | yes refl = cong (x ∷_) (strip-sound xs ys rest p)
    strip-sound (x ∷ xs) (y ∷ ys) rest () | no _

    strip-complete : ∀ xs rest → strip xs (xs ++ rest) ≡ just rest
    strip-complete [] rest = refl
    strip-complete (x ∷ xs) rest with x ≟ x
    ... | yes _ = strip-complete xs rest
    ... | no ¬p with ¬p refl
    ...   | ()

    splice-just : ∀ front s m u → splice front s m ≡ just u →
      Σ′ (List A) (λ rest → m ≡ just rest) (λ rest → u ≡ front ++ s ++ rest)
    splice-just front s (just rest) u refl = rest , refl , refl
    splice-just front s nothing u ()

    ≤-length : ∀ i (t : List A) → (i ≤ᵇ length t) ≡ true → length (take i t) ≡ i
    ≤-length i t p = length-take i t (≤ᵇ-true i (length t) p)

  -- Applying the inverse of an applied edit restores the text.
  apply₁-invert : ∀ e t u → apply₁ e t ≡ just u → apply₁ (invert₁ e) u ≡ just t
  apply₁-invert (edit i r s) t u p with i ≤ᵇ length t in le
  apply₁-invert (edit i r s) t u () | false
  ... | true with splice-just (take i t) s (strip r (drop i t)) u p
  ...   | rest , stripped , refl = undo
    where
    front-length : length (take i t) ≡ i
    front-length = ≤-length i t le

    fits : (i ≤ᵇ length (take i t ++ s ++ rest)) ≡ true
    fits = within (take i t) (s ++ rest) i front-length
      where
      within : ∀ (xs ys : List A) i → length xs ≡ i → (i ≤ᵇ length (xs ++ ys)) ≡ true
      within [] ys zero p = refl
      within (x ∷ xs) ys (suc i) refl = within xs ys i refl

    after-front : drop i (take i t ++ s ++ rest) ≡ s ++ rest
    after-front = drop-front (take i t) (s ++ rest) i front-length
      where
      drop-front : ∀ (xs ys : List A) i → length xs ≡ i → drop i (xs ++ ys) ≡ ys
      drop-front [] ys zero p = refl
      drop-front (x ∷ xs) ys (suc i) refl = drop-front xs ys i refl

    before-front : take i (take i t ++ s ++ rest) ≡ take i t
    before-front = take-front (take i t) (s ++ rest) i front-length
      where
      take-front : ∀ (xs ys : List A) i → length xs ≡ i → take i (xs ++ ys) ≡ xs
      take-front [] ys zero p = refl
      take-front (x ∷ xs) ys (suc i) refl = cong (x ∷_) (take-front xs ys i refl)

    restored : take i t ++ r ++ rest ≡ t
    restored =
      cong (take i t ++_) (sym (strip-sound r (drop i t) rest stripped)) ∙ take-++-drop i t

    undo : apply₁ (edit i s r) (take i t ++ s ++ rest) ≡ just t
    undo rewrite fits | after-front | before-front | strip-complete s rest = cong just restored

  -- The edit that replaces the n units at i, with the text it removes.
  strip-take : ∀ n xs → strip (take n xs) xs ≡ just (drop n xs)
  strip-take zero xs = refl
  strip-take (suc n) [] = refl
  strip-take (suc n) (x ∷ xs) with x ≟ x
  ... | yes _ = strip-take n xs
  ... | no ¬p with ¬p refl
  ...   | ()

  apply₁-replace : ∀ i n s t → i ≤ length t →
    apply₁ (edit i (take n (drop i t)) s) t ≡ just (take i t ++ s ++ drop n (drop i t))
  apply₁-replace i n s t p rewrite ≤⇒≤ᵇ p | strip-take n (drop i t) = refl

  -- Applying a composition applies one change, then the other.
  apply-compose : ∀ c d t → apply (c ∙ᶜ d) t ≡ (apply c t >>= apply d)
  apply-compose [] d t = refl
  apply-compose (e ∷ c) d t with apply₁ e t
  ... | just v = apply-compose c d v
  ... | nothing = refl

  -- Applying the inverse of an applied change restores the text.
  apply-invert : ∀ c t u → apply c t ≡ just u → apply (invert c) u ≡ just t
  apply-invert [] t u refl = refl
  apply-invert (e ∷ c) t u p with apply₁ e t in q
  apply-invert (e ∷ c) t u () | nothing
  ... | just v =
    apply-compose (invert c) (invert₁ e ∷ []) u
    ∙ cong (_>>= apply (invert₁ e ∷ [])) (apply-invert c v u p)
    ∙ cong (_>>= just) (apply₁-invert e t v q)

-- Inversion reverses composition and is an involution.
invert-compose : ∀ {A} (c d : Change A) → invert (c ∙ᶜ d) ≡ invert d ∙ᶜ invert c
invert-compose [] d = sym (++-[] (invert d))
invert-compose (e ∷ c) d =
  cong (_++ (invert₁ e ∷ [])) (invert-compose c d) ∙ ++-assoc (invert d) (invert c) (invert₁ e ∷ [])

invert-invert : ∀ {A} (c : Change A) → invert (invert c) ≡ c
invert-invert [] = refl
invert-invert (e ∷ c) = invert-compose (invert c) (invert₁ e ∷ []) ∙ cong (e ∷_) (invert-invert c)

-- Composition is associative, with the empty change as its unit.
compose-assoc : ∀ {A} (c d e : Change A) → (c ∙ᶜ d) ∙ᶜ e ≡ c ∙ᶜ (d ∙ᶜ e)
compose-assoc c d e = ++-assoc c d e

compose-identityˡ : ∀ {A} (c : Change A) → [] ∙ᶜ c ≡ c
compose-identityˡ c = refl

compose-identityʳ : ∀ {A} (c : Change A) → c ∙ᶜ [] ≡ c
compose-identityʳ c = ++-[] c
