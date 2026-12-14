{-# OPTIONS --safe --without-K #-}

-- Atomic styles after StyleX.
--
-- A style is a list of declarations. Merging styles concatenates them, and
-- the last declaration of a property under a condition wins. A resolved
-- style becomes one atomic class per property and condition, in a fixed
-- order, and the stylesheet is extracted from a module's style table ahead
-- of time. Proved here: the last declaration wins (`last-wins`), the class
-- list depends only on the resolved values (`deterministic`), no two
-- classes of one element set the same property under the same condition
-- (`one-class-per-key`), and every class an element uses has a rule in the
-- extracted stylesheet (`extract-covers`).
module styles.atomic where

open import prelude.bool using (Bool; true; false; not; _∧_; ∧-true-left; ∧-true-right)
open import prelude.decidable using (Dec; yes; no; DecEq; does)
open import prelude.equality using (_≡_; refl; sym; trans; cong; cong₂)
open import prelude.list using
  ( List; []; _∷_; _++_; map; concat; concat-map; All; Any; here; there; _∈_
  ; All-map; ∈-++; ∈-++ˡ; ∈-++ʳ; ∈-map
  )
open import prelude.logic using (_×_; _,_; fst; snd; ¬_; ⊥-elim; _⊎_; inj₁; inj₂)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.string using (String; _++ˢ_)
open import styles.css using
  ( Condition; base; hover; focus-visible; wide; Property; color
  ; background-color; border-color; display; padding; margin; gap; width
  ; font-size; font-weight; Value; property-name; value-text; value-code
  ; condition-index; property-index; decimal; _≟ᶜ_; _≟ᵖ_
  )

------------------------------------------------------------------------
-- Declarations and styles

data Declaration : Set where
  declare : Condition → (p : Property) → Value p → Declaration

Style : Set
Style = List Declaration

infix 7 _≔_
infixr 6 _∶_

-- A declaration that always applies.
_≔_ : (p : Property) → Value p → Declaration
p ≔ v = declare base p v

-- A declaration under a condition, as in `hover ∶ color ≔ rgb 0 0 0`.
_∶_ : Condition → Declaration → Declaration
c ∶ declare _ p v = declare c p v

-- The value a declaration gives a property under a condition, if any.
pick : Declaration → (c : Condition) (p : Property) → Maybe (Value p)
pick (declare c′ p′ v) c p with c ≟ᶜ c′ | p ≟ᵖ p′
... | yes refl | yes refl = just v
... | yes _ | no _ = nothing
... | no _ | _ = nothing

first : ∀ {A : Set} → Maybe A → Maybe A → Maybe A
first (just x) _ = just x
first nothing y = y

-- The winning value: the last declaration of the property under the
-- condition.
resolve : Style → (c : Condition) (p : Property) → Maybe (Value p)
resolve [] _ _ = nothing
resolve (d ∷ ds) c p = first (resolve ds c p) (pick d c p)

first-nothing : ∀ {A : Set} (x : Maybe A) → first x nothing ≡ x
first-nothing (just _) = refl
first-nothing nothing = refl

first-assoc : ∀ {A : Set} (x y z : Maybe A) →
  first (first x y) z ≡ first x (first y z)
first-assoc (just _) _ _ = refl
first-assoc nothing _ _ = refl

-- Later declarations win: merging `a` and `b` takes `b`'s value where `b`
-- declares one and `a`'s otherwise.
last-wins : ∀ (a b : Style) c p →
  resolve (a ++ b) c p ≡ first (resolve b c p) (resolve a c p)
last-wins [] b c p = sym (first-nothing (resolve b c p))
last-wins (d ∷ a) b c p =
  trans (cong (λ r → first r (pick d c p)) (last-wins a b c p))
    (first-assoc (resolve b c p) (resolve a c p) (pick d c p))

------------------------------------------------------------------------
-- Atomic classes

record Atom : Set where
  constructor atom
  field
    condition : Condition
    property : Property
    value : Value property

Key : Set
Key = Condition × Property

key : Atom → Key
key (atom c p _) = c , p

conditions : List Condition
conditions = base ∷ hover ∷ focus-visible ∷ wide ∷ []

properties : List Property
properties =
  color ∷ background-color ∷ border-color ∷ display ∷ padding ∷ margin ∷
  gap ∷ width ∷ font-size ∷ font-weight ∷ []

-- Every key in the fixed order of the class list.
keys : List Key
keys = concat-map (λ c → map (c ,_) properties) conditions

found : (c : Condition) (p : Property) → Maybe (Value p) → List Atom
found c p nothing = []
found c p (just v) = atom c p v ∷ []

atom-at : Style → Key → List Atom
atom-at s (c , p) = found c p (resolve s c p)

-- At most one atom per key, in key order.
atoms : Style → List Atom
atoms s = concat-map (atom-at s) keys

class-name : Atom → String
class-name (atom c p v) =
  "x" ++ˢ decimal (condition-index c) ++ˢ "_" ++ˢ decimal (property-index p)
    ++ˢ "_" ++ˢ value-code p v

-- `stylex.props`: the classes of the merged styles.
props : List Style → List String
props ss = map class-name (atoms (concat ss))

-- The value of a `class` attribute: the classes separated by spaces.
class-attribute : List Style → String
class-attribute ss = joined (props ss)
  where
  joined : List String → String
  joined [] = ""
  joined (n ∷ []) = n
  joined (n ∷ ns) = n ++ˢ " " ++ˢ joined ns

-- The class list depends only on the resolved values.
deterministic : ∀ (a b : Style) → (∀ c p → resolve a c p ≡ resolve b c p) →
  atoms a ≡ atoms b
deterministic a b same = along keys
  where
  along : ∀ ks → concat-map (atom-at a) ks ≡ concat-map (atom-at b) ks
  along [] = refl
  along ((c , p) ∷ ks) =
    cong₂ _++_ (cong (found c p) (same c p)) (along ks)

------------------------------------------------------------------------
-- One class per property and condition

data Distinct {A : Set} : List A → Set where
  [] : Distinct []
  _∷_ : ∀ {x xs} → All (λ y → ¬ (x ≡ y)) xs → Distinct xs → Distinct (x ∷ xs)

data Sublist {A : Set} : List A → List A → Set where
  [] : Sublist [] []
  skip : ∀ {xs ys y} → Sublist xs ys → Sublist xs (y ∷ ys)
  keep : ∀ {xs ys x} → Sublist xs ys → Sublist (x ∷ xs) (x ∷ ys)

sublist-all : ∀ {A : Set} {P : A → Set} {xs ys} → Sublist xs ys → All P ys →
  All P xs
sublist-all [] [] = []
sublist-all (skip s) (_ ∷ a) = sublist-all s a
sublist-all (keep s) (p ∷ a) = p ∷ sublist-all s a

sublist-distinct : ∀ {A : Set} {xs ys : List A} → Sublist xs ys →
  Distinct ys → Distinct xs
sublist-distinct [] [] = []
sublist-distinct (skip s) (_ ∷ d) = sublist-distinct s d
sublist-distinct (keep s) (a ∷ d) = sublist-all s a ∷ sublist-distinct s d

-- Decide distinctness by evaluation.
all-apart : ∀ {A : Set} → DecEq A → A → List A → Bool
all-apart eq x [] = true
all-apart eq x (y ∷ ys) = not (does (eq x y)) ∧ all-apart eq x ys

distinct? : ∀ {A : Set} → DecEq A → List A → Bool
distinct? eq [] = true
distinct? eq (x ∷ xs) = all-apart eq x xs ∧ distinct? eq xs

apart-sound : ∀ {A : Set} (eq : DecEq A) x ys → all-apart eq x ys ≡ true →
  All (λ y → ¬ (x ≡ y)) ys
apart-sound eq x [] _ = []
apart-sound eq x (y ∷ ys) ok =
  differ (eq x y) (∧-true-left _ ok) ∷
    apart-sound eq x ys (∧-true-right (not (does (eq x y))) ok)
  where
  differ : (d : Dec (x ≡ y)) → not (does d) ≡ true → ¬ (x ≡ y)
  differ (yes _) ()
  differ (no ne) _ = ne

distinct-sound : ∀ {A : Set} (eq : DecEq A) xs → distinct? eq xs ≡ true →
  Distinct xs
distinct-sound eq [] _ = []
distinct-sound eq (x ∷ xs) ok =
  apart-sound eq x xs (∧-true-left _ ok) ∷
    distinct-sound eq xs (∧-true-right (all-apart eq x xs) ok)

pair : ∀ {c c′ : Condition} {p p′ : Property} → Dec (c ≡ c′) → Dec (p ≡ p′) →
  Dec (_≡_ {A = Key} (c , p) (c′ , p′))
pair (yes refl) (yes refl) = yes refl
pair (yes _) (no ne) = no (λ eq → ne (cong snd eq))
pair (no ne) _ = no (λ eq → ne (cong fst eq))

_≟ᵏ_ : DecEq Key
(c , p) ≟ᵏ (c′ , p′) = pair (c ≟ᶜ c′) (p ≟ᵖ p′)

keys-distinct : Distinct keys
keys-distinct = distinct-sound _≟ᵏ_ keys refl

atoms-sublist : ∀ s ks → Sublist (map key (concat-map (atom-at s) ks)) ks
atoms-sublist s [] = []
atoms-sublist s ((c , p) ∷ ks) = at (resolve s c p)
  where
  at : (m : Maybe (Value p)) →
    Sublist (map key (found c p m ++ concat-map (atom-at s) ks)) ((c , p) ∷ ks)
  at nothing = skip (atoms-sublist s ks)
  at (just v) = keep (atoms-sublist s ks)

-- No two classes of a resolved style set the same property under the
-- same condition, so their order in the stylesheet never matters.
one-class-per-key : ∀ s → Distinct (map key (atoms s))
one-class-per-key s = sublist-distinct (atoms-sublist s keys) keys-distinct

------------------------------------------------------------------------
-- Static extraction

record Rule : Set where
  constructor rule
  field
    class : String
    css : String

declared : Declaration → Atom
declared (declare c p v) = atom c p v

block : Atom → String
block (atom _ p v) =
  "{" ++ˢ property-name p ++ˢ ":" ++ˢ value-text p v ++ˢ "}"

selector : Condition → String → String
selector base n = "." ++ˢ n
selector hover n = "." ++ˢ n ++ˢ ":hover"
selector focus-visible n = "." ++ˢ n ++ˢ ":focus-visible"
selector wide n = "." ++ˢ n

wrap : Condition → String → String
wrap wide r = "@media (min-width: 768px){" ++ˢ r ++ˢ "}"
wrap _ r = r

rule-of : Declaration → Rule
rule-of d = rule (class-name (declared d))
  (wrap (Atom.condition (declared d))
    (selector (Atom.condition (declared d)) (class-name (declared d))
      ++ˢ block (declared d)))

-- The rules of a module's style table, one per declaration.
extract : List Style → List Rule
extract table = map rule-of (concat table)

classes : List Rule → List String
classes rs = map Rule.class rs

source : Atom → Declaration
source (atom c p v) = declare c p v

pick-from : ∀ d c p {v} → pick d c p ≡ just v → source (atom c p v) ≡ d
pick-from (declare c′ p′ v′) c p eq with c ≟ᶜ c′ | p ≟ᵖ p′
pick-from (declare c′ p′ v′) c p refl | yes refl | yes refl = refl
pick-from (declare c′ p′ v′) c p () | yes refl | no _
pick-from (declare c′ p′ v′) c p () | no _ | _

-- A resolved value comes from a declaration of the style.
resolve-from : ∀ s c p {v} → resolve s c p ≡ just v → source (atom c p v) ∈ s
resolve-from [] c p ()
resolve-from (d ∷ ds) c p {v} eq = split (resolve ds c p) refl eq
  where
  split : (m : Maybe (Value p)) → resolve ds c p ≡ m →
    first m (pick d c p) ≡ just v → source (atom c p v) ∈ (d ∷ ds)
  split (just w) r refl = there (resolve-from ds c p r)
  split nothing _ e = here (pick-from d c p e)

atoms-from : ∀ s → All (λ a → source a ∈ s) (atoms s)
atoms-from s = along keys
  where
  along : ∀ ks → All (λ a → source a ∈ s) (concat-map (atom-at s) ks)
  along [] = []
  along ((c , p) ∷ ks) = at (resolve s c p) refl
    where
    at : (m : Maybe (Value p)) → resolve s c p ≡ m →
      All (λ a → source a ∈ s) (found c p m ++ concat-map (atom-at s) ks)
    at nothing _ = along ks
    at (just v) r = resolve-from s c p r ∷ along ks

∈-concat : ∀ {A : Set} {x : A} {s : List A} {table : List (List A)} →
  x ∈ s → s ∈ table → x ∈ concat table
∈-concat x∈s (here refl) = ∈-++ˡ x∈s
∈-concat {table = s′ ∷ _} x∈s (there s∈t) = ∈-++ʳ s′ (∈-concat x∈s s∈t)

concat-within : ∀ {A : Set} {x : A} {table : List (List A)} (ss : List (List A)) →
  All (_∈ table) ss → x ∈ concat ss → x ∈ concat table
concat-within [] [] ()
concat-within (s ∷ ss) (s∈t ∷ rest) x∈ with ∈-++ s x∈
... | inj₁ x∈s = ∈-concat x∈s s∈t
... | inj₂ x∈ss = concat-within ss rest x∈ss

class-source : ∀ a → class-name a ≡ Rule.class (rule-of (source a))
class-source (atom _ _ _) = refl

-- Every class that `props` gives an element drawn from a style table has a
-- rule in the stylesheet extracted from that table.
extract-covers : ∀ (table ss : List Style) → All (_∈ table) ss →
  All (_∈ classes (extract table)) (props ss)
extract-covers table ss within =
  All-map (cover (atoms (concat ss)) (atoms-from (concat ss)))
  where
  cover : ∀ as → All (λ a → source a ∈ concat ss) as →
    All (λ a → class-name a ∈ classes (extract table)) as
  cover [] [] = []
  cover (a ∷ as) (a∈ ∷ rest) =
    subst-class a (∈-map Rule.class (∈-map rule-of (concat-within ss within a∈)))
      ∷ cover as rest
    where
    subst-class : ∀ a → Rule.class (rule-of (source a)) ∈ classes (extract table) →
      class-name a ∈ classes (extract table)
    subst-class (atom _ _ _) i = i
