module string_matching where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Char.Properties using (primCharToNatInjective)
open import Agda.Builtin.String using (String; primStringToList)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Equality using (_≡_; refl)

-- String matching with the Knuth–Morris–Pratt automaton, and a naive
-- search to compare it with.
--
-- KMP reads the text once. Its state is the length q of the longest
-- prefix of the pattern known to end at the current position; on a
-- mismatch it falls back to a border of that prefix, a shorter prefix
-- that is also a suffix of it, instead of re-reading the text.
--
-- Proved: every position KMP reports is an occurrence. Each report carries
-- the split `text ≡ before ++ pattern ++ after`, and the automaton's
-- invariant, that the prefix of length q is a suffix of the text read, is
-- maintained by construction. The naive search is proved sound and
-- complete: it reports every occurrence. KMP's completeness is not proved;
-- its agreement with the naive search is computed on the samples below.
-- The failure function is the longest proper border, found by search; the
-- proofs use only that it is a border.

infixr 5 _++_
infixr 2 _×_
infix  4 _∈_
infix  3 ¬_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

¬_ : Set → Set
¬ A = A → ⊥

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

data Dec (P : Set) : Set where
  yes : P → Dec P
  no  : ¬ P → Dec P

------------------------------------------------------------------------
-- Lists

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-assoc : ∀ {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

++-[] : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-[] []       = refl
++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

length-++ : ∀ {A : Set} (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ []       ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

take : ∀ {A : Set} → Nat → List A → List A
take zero    xs       = []
take (suc n) []       = []
take (suc n) (x ∷ xs) = x ∷ take n xs

at : ∀ {A : Set} → List A → Nat → Maybe A
at []       n       = nothing
at (x ∷ xs) zero    = just x
at (x ∷ xs) (suc n) = at xs n

take-all : ∀ {A : Set} (xs : List A) → take (length xs) xs ≡ xs
take-all []       = refl
take-all (x ∷ xs) = cong (x ∷_) (take-all xs)

-- Extending a prefix by the next element.
take-snoc : ∀ {A : Set} (xs : List A) q d → at xs q ≡ just d →
            take (suc q) xs ≡ take q xs ++ d ∷ []
take-snoc (x ∷ xs) zero    d refl = refl
take-snoc (x ∷ xs) (suc q) d e    = cong (x ∷_) (take-snoc xs q d e)
take-snoc []       q       d ()

map : ∀ {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

-- Characters compare by code point.
suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-inj refl = refl

nat-eq : (m n : Nat) → Dec (m ≡ n)
nat-eq zero    zero    = yes refl
nat-eq zero    (suc n) = no (λ ())
nat-eq (suc m) zero    = no (λ ())
nat-eq (suc m) (suc n) with nat-eq m n
... | yes p = yes (cong suc p)
... | no ¬p = no (λ q → ¬p (suc-inj q))

char-eq : (c d : Char) → Dec (c ≡ d)
char-eq c d with nat-eq (primCharToNat c) (primCharToNat d)
... | yes e = yes (primCharToNatInjective c d e)
... | no ne = no (λ e → ne (cong primCharToNat e))

list-eq : (xs ys : List Char) → Dec (xs ≡ ys)
list-eq []       []       = yes refl
list-eq []       (_ ∷ _)  = no (λ ())
list-eq (_ ∷ _)  []       = no (λ ())
list-eq (x ∷ xs) (y ∷ ys) with char-eq x y | list-eq xs ys
... | yes e | yes f = yes (cong₂ _∷_ e f)
... | no ne | _     = no (λ { refl → ne refl })
... | yes _ | no nf = no (λ { refl → nf refl })

------------------------------------------------------------------------
-- Occurrences

Text : Set
Text = List Char

data Occ (p t : Text) : Set where
  occ : (before after : Text) → t ≡ before ++ (p ++ after) → Occ p t

position : ∀ {p t} → Occ p t → Nat
position (occ before _ _) = length before

-- xs is a suffix of ys. The witness is built from lists only, so the
-- positions it determines compute even where the equation does not.
Suffix : Text → Text → Set
Suffix xs ys = Σ Text (λ zs → ys ≡ zs ++ xs)

suffix-[] : ∀ ys → Suffix [] ys
suffix-[] ys = ys , sym (++-[] ys)

suffix-trans : ∀ {xs ys zs} → Suffix xs ys → Suffix ys zs → Suffix xs zs
suffix-trans {xs} (a , e₁) (b , e₂) =
  b ++ a , trans e₂ (trans (cong (b ++_) e₁) (sym (++-assoc b a xs)))

suffix? : (xs ys : Text) → Maybe (Suffix xs ys)
suffix? xs [] with list-eq [] xs
... | yes e = just ([] , e)
... | no _  = nothing
suffix? xs (y ∷ ys) with list-eq (y ∷ ys) xs
... | yes e = just ([] , e)
... | no _  with suffix? xs ys
...   | just (zs , e) = just (y ∷ zs , cong (y ∷_) e)
...   | nothing       = nothing

------------------------------------------------------------------------
-- The Knuth–Morris–Pratt automaton for a pattern p

module KMP (p : Text) where

  -- The longest proper border of the prefix of length q + 1: the longest
  -- shorter prefix that is also its suffix. The empty prefix always is.
  longest : (q k : Nat) → Σ Nat (λ j → Suffix (take j p) (take (suc q) p))
  longest q zero    = 0 , suffix-[] _
  longest q (suc k) with suffix? (take (suc k) p) (take (suc q) p)
  ... | just s  = suc k , s
  ... | nothing = longest q k

  border : ∀ q → Σ Nat (λ j → Suffix (take j p) (take (suc q) p))
  border q = longest q q

  -- After reading c, the prefix of length q grows if p continues with c;
  -- otherwise fall back to borders until one does. Fuel bounds the
  -- fallbacks; when it runs out, the empty prefix is still correct.
  advance  : ∀ (fuel q : Nat) read → Suffix (take q p) read → (c : Char) →
             Σ Nat (λ q' → Suffix (take q' p) (read ++ c ∷ []))
  next     : ∀ (fuel q : Nat) read → Suffix (take q p) read → (c : Char) →
             (m : Maybe Char) → at p q ≡ m →
             Σ Nat (λ q' → Suffix (take q' p) (read ++ c ∷ []))
  fallback : ∀ (fuel q : Nat) read → Suffix (take q p) read → (c : Char) →
             Σ Nat (λ q' → Suffix (take q' p) (read ++ c ∷ []))

  advance fuel q read s c = next fuel q read s c (at p q) refl

  next fuel q read (zs , r) c (just d) e with char-eq d c
  ... | yes d≡c =
    suc q , zs ,
    trans (cong (_++ c ∷ []) r)
    (trans (++-assoc zs (take q p) (c ∷ []))
           (cong (zs ++_) (sym (trans (take-snoc p q d e)
                                       (cong (λ x → take q p ++ x ∷ []) d≡c)))))
  ... | no _ = fallback fuel q read (zs , r) c
  next fuel q read s c nothing e = fallback fuel q read s c

  fallback zero    q       read s c = 0 , suffix-[] _
  fallback (suc f) zero    read s c = 0 , suffix-[] _
  fallback (suc f) (suc q) read s c with border q
  ... | j , b = advance f j read (suffix-trans b s) c

  -- Run over the rest of the text, keeping `text ≡ read ++ rest`.
  run : (t read : Text) (q : Nat) → Suffix (take q p) read → (rest : Text) →
        t ≡ read ++ rest → List (Occ p t)
  run t read q s []         w = []
  run t read q s (c ∷ rest) w with advance (suc (length p)) q read s c
  ... | q' , zs , r with nat-eq q' (length p)
  ...   | yes full = occ zs rest found ∷ run t (read ++ c ∷ []) q' (zs , r) rest w'
    where
    w' = trans w (sym (++-assoc read (c ∷ []) rest))
    found : t ≡ zs ++ (p ++ rest)
    found = trans w'
            (trans (cong (_++ rest) r)
            (trans (cong (λ x → (zs ++ x) ++ rest)
                         (trans (cong (λ n → take n p) full) (take-all p)))
                   (++-assoc zs p rest)))
  ...   | no _ = run t (read ++ c ∷ []) q' (zs , r) rest
                   (trans w (sym (++-assoc read (c ∷ []) rest)))

  search : (t : Text) → List (Occ p t)
  search t = run t [] 0 (suffix-[] []) t refl

kmp : (p t : Text) → List Nat
kmp p t = map position (KMP.search p t)

-- Soundness: each reported position starts an occurrence.
∈-map : ∀ {A B : Set} (f : A → B) {y} xs → y ∈ map f xs → Σ A (λ x → (x ∈ xs) × (f x ≡ y))
∈-map f (x ∷ xs) here      = x , here , refl
∈-map f (x ∷ xs) (there m) with ∈-map f xs m
... | z , i , e = z , there i , e

kmp-sound : ∀ p t i → i ∈ kmp p t →
            Σ Text (λ u → Σ Text (λ v → (t ≡ u ++ (p ++ v)) × (length u ≡ i)))
kmp-sound p t i m with ∈-map position (KMP.search p t) m
... | occ u v e , _ , l = u , v , e , l

------------------------------------------------------------------------
-- Naive search, sound and complete

prefix? : (xs ys : Text) → Maybe (Σ Text (λ zs → ys ≡ xs ++ zs))
prefix? []       ys       = just (ys , refl)
prefix? (x ∷ xs) []       = nothing
prefix? (x ∷ xs) (y ∷ ys) with char-eq x y
... | no _  = nothing
... | yes e with prefix? xs ys
...   | just (zs , r) = just (zs , cong₂ _∷_ (sym e) r)
...   | nothing       = nothing

data IsJust {A : Set} : Maybe A → Set where
  is-just : ∀ {x} → IsJust (just x)

prefix-complete : ∀ xs zs → IsJust (prefix? xs (xs ++ zs))
prefix-complete []       zs = is-just
prefix-complete (x ∷ xs) zs with char-eq x x
... | no ne = ⊥-elim (ne refl)
... | yes e with prefix? xs (xs ++ zs) | prefix-complete xs zs
...   | just _  | _  = is-just
...   | nothing | ()

module Naive (p : Text) where

  check : ∀ t u rest → t ≡ u ++ rest → List (Occ p t) → List (Occ p t)
  check t u rest w later with prefix? p rest
  ... | just (v , r) = occ u v (trans w (cong (u ++_) r)) ∷ later
  ... | nothing      = later

  scan : ∀ t u rest → t ≡ u ++ rest → List (Occ p t)
  scan t u []         w = check t u [] w []
  scan t u (c ∷ rest) w =
    check t u (c ∷ rest) w
          (scan t (u ++ c ∷ []) rest (trans w (sym (++-assoc u (c ∷ []) rest))))

  search : (t : Text) → List (Occ p t)
  search t = scan t [] t refl

  check-keeps : ∀ t u rest w later n → n ∈ map position later →
                n ∈ map position (check t u rest w later)
  check-keeps t u rest w later n m with prefix? p rest
  ... | just _  = there m
  ... | nothing = m

  check-finds : ∀ t u rest w later → IsJust (prefix? p rest) →
                length u ∈ map position (check t u rest w later)
  check-finds t u rest w later j with prefix? p rest
  ... | just _ = here
  check-finds t u rest w later () | nothing

  scan-finds : ∀ t u rest w → IsJust (prefix? p rest) → length u ∈ map position (scan t u rest w)
  scan-finds t u []         w j = check-finds t u [] w [] j
  scan-finds t u (c ∷ rest) w j = check-finds t u (c ∷ rest) w _ j

  subst : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
  subst P refl p = p

  -- If rest is b ++ p ++ v, the scan from u reports position |u ++ b|.
  scan-complete : ∀ t u b v w → length (u ++ b) ∈ map position (scan t u (b ++ (p ++ v)) w)
  scan-complete t u [] v w =
    subst (λ n → n ∈ map position (scan t u (p ++ v) w)) (sym (cong length (++-[] u)))
          (scan-finds t u (p ++ v) w (prefix-complete p v))
  scan-complete t u (c ∷ b) v w =
    check-keeps t u (c ∷ (b ++ (p ++ v))) w _ _
      (subst (λ n → n ∈ map position (scan t (u ++ c ∷ []) (b ++ (p ++ v)) w'))
             (cong length (++-assoc u (c ∷ []) b))
             (scan-complete t (u ++ c ∷ []) b v w'))
    where
    w' = trans w (sym (++-assoc u (c ∷ []) (b ++ (p ++ v))))

naive : (p t : Text) → List Nat
naive p t = map position (Naive.search p t)

naive-sound : ∀ p t i → i ∈ naive p t →
              Σ Text (λ u → Σ Text (λ v → (t ≡ u ++ (p ++ v)) × (length u ≡ i)))
naive-sound p t i m with ∈-map position (Naive.search p t) m
... | occ u v e , _ , l = u , v , e , l

naive-complete : ∀ p u v → length u ∈ naive p (u ++ (p ++ v))
naive-complete p u v = Naive.scan-complete p (u ++ (p ++ v)) [] u v refl

------------------------------------------------------------------------
-- Computed: KMP and the naive search agree on these samples

str : String → Text
str = primStringToList

sample₁ : kmp (str "abab") (str "abababcabab") ≡ 0 ∷ 2 ∷ 7 ∷ []
sample₁ = refl

agree₁ : kmp (str "abab") (str "abababcabab") ≡ naive (str "abab") (str "abababcabab")
agree₁ = refl

sample₂ : kmp (str "aab") (str "aaabaabaaab") ≡ 1 ∷ 4 ∷ 8 ∷ []
sample₂ = refl

agree₂ : kmp (str "aab") (str "aaabaabaaab") ≡ naive (str "aab") (str "aaabaabaaab")
agree₂ = refl

agree₃ : kmp (str "aaa") (str "aaaaa") ≡ naive (str "aaa") (str "aaaaa")
agree₃ = refl

-- The failure function of "ababaca": the border lengths 0 0 1 2 3 0 1.
borders : map (λ q → fst (KMP.border (str "ababaca") q)) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ []) ≡
          0 ∷ 0 ∷ 1 ∷ 2 ∷ 3 ∷ 0 ∷ 1 ∷ []
borders = refl
