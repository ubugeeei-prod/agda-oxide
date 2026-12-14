module hash_maps where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A hash map with separate chaining: a fixed array of buckets, each an
-- association list, and a hash function choosing a key's bucket.
--
-- Proved, for every hash function: the lookup laws of insert and delete;
-- that every key stays in the bucket its hash names; and that any sequence
-- of inserts and deletes answers every lookup exactly as an association
-- list does. The proofs never use the hash's distribution, which affects
-- only speed. Computed: a map with colliding keys.

infixr 2 _×_
infixr 1 _⊎_
infix  3 ¬_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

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

data Dec (P : Set) : Set where
  yes : P → Dec P
  no  : ¬ P → Dec P

suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-inj refl = refl

nat-eq : (m n : Nat) → Dec (m ≡ n)
nat-eq zero    zero    = yes refl
nat-eq zero    (suc n) = no (λ ())
nat-eq (suc m) zero    = no (λ ())
nat-eq (suc m) (suc n) with nat-eq m n
... | yes p = yes (cong suc p)
... | no ¬p = no (λ q → ¬p (suc-inj q))

------------------------------------------------------------------------
-- Fixed-size arrays

data Fin : Nat → Set where
  fzero : ∀ {n} → Fin (suc n)
  fsuc  : ∀ {n} → Fin n → Fin (suc n)

fsuc-inj : ∀ {n} {i j : Fin n} → fsuc i ≡ fsuc j → i ≡ j
fsuc-inj refl = refl

fin-eq : ∀ {n} (i j : Fin n) → Dec (i ≡ j)
fin-eq fzero    fzero    = yes refl
fin-eq fzero    (fsuc j) = no (λ ())
fin-eq (fsuc i) fzero    = no (λ ())
fin-eq (fsuc i) (fsuc j) with fin-eq i j
... | yes p = yes (cong fsuc p)
... | no ¬p = no (λ q → ¬p (fsuc-inj q))

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

replicate : ∀ {A : Set} n → A → Vec A n
replicate zero    x = []
replicate (suc n) x = x ∷ replicate n x

get : ∀ {A : Set} {n} → Vec A n → Fin n → A
get (x ∷ xs) fzero    = x
get (x ∷ xs) (fsuc i) = get xs i

modify : ∀ {A : Set} {n} → Fin n → (A → A) → Vec A n → Vec A n
modify fzero    f (x ∷ xs) = f x ∷ xs
modify (fsuc i) f (x ∷ xs) = x ∷ modify i f xs

get-modify-same : ∀ {A : Set} {n} i (f : A → A) (v : Vec A n) →
                  get (modify i f v) i ≡ f (get v i)
get-modify-same fzero    f (x ∷ xs) = refl
get-modify-same (fsuc i) f (x ∷ xs) = get-modify-same i f xs

get-modify-other : ∀ {A : Set} {n} i j (f : A → A) (v : Vec A n) → ¬ i ≡ j →
                   get (modify i f v) j ≡ get v j
get-modify-other fzero    fzero    f (x ∷ xs) ne = ⊥-elim (ne refl)
get-modify-other fzero    (fsuc j) f (x ∷ xs) ne = refl
get-modify-other (fsuc i) fzero    f (x ∷ xs) ne = refl
get-modify-other (fsuc i) (fsuc j) f (x ∷ xs) ne =
  get-modify-other i j f xs (λ e → ne (cong fsuc e))

------------------------------------------------------------------------
-- Buckets: association lists without a size bound

module Bucket (A : Set) where

  Bucket : Set
  Bucket = List (Nat × A)

  lookupB : Nat → Bucket → Maybe A
  lookupB k []             = nothing
  lookupB k ((k' , v) ∷ b) with nat-eq k k'
  ... | yes _ = just v
  ... | no _  = lookupB k b

  -- Replace the binding of k, or append one.
  insertB : Nat → A → Bucket → Bucket
  insertB k v []               = (k , v) ∷ []
  insertB k v ((k' , v') ∷ b) with nat-eq k k'
  ... | yes _ = (k , v) ∷ b
  ... | no _  = (k' , v') ∷ insertB k v b

  -- Remove every binding of k.
  deleteB : Nat → Bucket → Bucket
  deleteB k []              = []
  deleteB k ((k' , v) ∷ b) with nat-eq k k'
  ... | yes _ = deleteB k b
  ... | no _  = (k' , v) ∷ deleteB k b

  lookupB-head : ∀ k v b → lookupB k ((k , v) ∷ b) ≡ just v
  lookupB-head k v b with nat-eq k k
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p refl)

  lookupB-skip : ∀ k k' v b → ¬ k ≡ k' → lookupB k ((k' , v) ∷ b) ≡ lookupB k b
  lookupB-skip k k' v b ne with nat-eq k k'
  ... | yes p = ⊥-elim (ne p)
  ... | no _  = refl

  insertB-same : ∀ k v b → lookupB k (insertB k v b) ≡ just v
  insertB-same k v []               = lookupB-head k v []
  insertB-same k v ((k' , v') ∷ b) with nat-eq k k'
  ... | yes _ = lookupB-head k v b
  ... | no ne = trans (lookupB-skip k k' v' (insertB k v b) ne) (insertB-same k v b)

  insertB-other : ∀ k k' v b → ¬ k' ≡ k → lookupB k' (insertB k v b) ≡ lookupB k' b
  insertB-other k k' v [] ne = lookupB-skip k' k v [] ne
  insertB-other k k' v ((j , w) ∷ b) ne with nat-eq k j
  ... | yes refl = trans (lookupB-skip k' k v b ne) (sym (lookupB-skip k' k w b ne))
  ... | no _ with nat-eq k' j
  ...   | yes _ = refl
  ...   | no _  = insertB-other k k' v b ne

  deleteB-same : ∀ k b → lookupB k (deleteB k b) ≡ nothing
  deleteB-same k []             = refl
  deleteB-same k ((k' , v) ∷ b) with nat-eq k k'
  ... | yes _ = deleteB-same k b
  ... | no ne = trans (lookupB-skip k k' v (deleteB k b) ne) (deleteB-same k b)

  deleteB-other : ∀ k k' b → ¬ k' ≡ k → lookupB k' (deleteB k b) ≡ lookupB k' b
  deleteB-other k k' []             ne = refl
  deleteB-other k k' ((j , w) ∷ b) ne with nat-eq k j
  ... | yes refl = trans (deleteB-other k k' b ne) (sym (lookupB-skip k' k w b ne))
  ... | no _ with nat-eq k' j
  ...   | yes _ = refl
  ...   | no _  = deleteB-other k k' b ne

------------------------------------------------------------------------
-- The hash map, for any number of buckets and any hash function

module HashMap (A : Set) (m : Nat) (hash : Nat → Fin m) where

  open Bucket A using (Bucket; lookupB; insertB; deleteB; insertB-same;
                       insertB-other; deleteB-same; deleteB-other)

  Map : Set
  Map = Vec Bucket m

  empty : Map
  empty = replicate m []

  lookup : Map → Nat → Maybe A
  lookup h k = lookupB k (get h (hash k))

  insert : Nat → A → Map → Map
  insert k v h = modify (hash k) (insertB k v) h

  delete : Nat → Map → Map
  delete k h = modify (hash k) (deleteB k) h

  get-replicate : ∀ {B : Set} n (x : B) i → get (replicate n x) i ≡ x
  get-replicate (suc n) x fzero    = refl
  get-replicate (suc n) x (fsuc i) = get-replicate n x i

  lookup-empty : ∀ k → lookup empty k ≡ nothing
  lookup-empty k = cong (lookupB k) (get-replicate m [] (hash k))

  lookup-insert-same : ∀ h k v → lookup (insert k v h) k ≡ just v
  lookup-insert-same h k v =
    trans (cong (lookupB k) (get-modify-same (hash k) (insertB k v) h))
          (insertB-same k v (get h (hash k)))

  -- A different key is answered from its own bucket, which either is the
  -- updated one, where the bucket law applies, or is untouched.
  lookup-insert-other : ∀ h k k' v → ¬ k' ≡ k → lookup (insert k v h) k' ≡ lookup h k'
  lookup-insert-other h k k' v ne with fin-eq (hash k) (hash k')
  ... | yes e =
    trans (cong (λ i → lookupB k' (get (modify (hash k) (insertB k v) h) i)) (sym e))
    (trans (cong (lookupB k') (get-modify-same (hash k) (insertB k v) h))
    (trans (insertB-other k k' v (get h (hash k)) ne)
           (cong (λ i → lookupB k' (get h i)) e)))
  ... | no d = cong (lookupB k') (get-modify-other (hash k) (hash k') (insertB k v) h d)

  lookup-delete-same : ∀ h k → lookup (delete k h) k ≡ nothing
  lookup-delete-same h k =
    trans (cong (lookupB k) (get-modify-same (hash k) (deleteB k) h))
          (deleteB-same k (get h (hash k)))

  lookup-delete-other : ∀ h k k' → ¬ k' ≡ k → lookup (delete k h) k' ≡ lookup h k'
  lookup-delete-other h k k' ne with fin-eq (hash k) (hash k')
  ... | yes e =
    trans (cong (λ i → lookupB k' (get (modify (hash k) (deleteB k) h) i)) (sym e))
    (trans (cong (lookupB k') (get-modify-same (hash k) (deleteB k) h))
    (trans (deleteB-other k k' (get h (hash k)) ne)
           (cong (λ i → lookupB k' (get h i)) e)))
  ... | no d = cong (lookupB k') (get-modify-other (hash k) (hash k') (deleteB k) h d)

  ----------------------------------------------------------------------
  -- Every key lives in the bucket its hash names.

  data All (P : Nat × A → Set) : Bucket → Set where
    []  : All P []
    _∷_ : ∀ {e b} → P e → All P b → All P (e ∷ b)

  InPlace : Map → Set
  InPlace h = ∀ i → All (λ e → hash (fst e) ≡ i) (get h i)

  insertB-all : ∀ {P : Nat × A → Set} k v b → P (k , v) → All P b → All P (insertB k v b)
  insertB-all k v []               p []       = p ∷ []
  insertB-all k v ((k' , v') ∷ b) p (q ∷ qs) with nat-eq k k'
  ... | yes _ = p ∷ qs
  ... | no _  = q ∷ insertB-all k v b p qs

  deleteB-all : ∀ {P : Nat × A → Set} k b → All P b → All P (deleteB k b)
  deleteB-all k []              []       = []
  deleteB-all k ((k' , v) ∷ b) (q ∷ qs) with nat-eq k k'
  ... | yes _ = deleteB-all k b qs
  ... | no _  = q ∷ deleteB-all k b qs

  subst : ∀ {B : Set} (P : B → Set) {x y : B} → x ≡ y → P x → P y
  subst P refl p = p

  empty-in-place : InPlace empty
  empty-in-place i = subst (All (λ e → hash (fst e) ≡ i)) (sym (get-replicate m [] i)) []

  insert-in-place : ∀ h k v → InPlace h → InPlace (insert k v h)
  insert-in-place h k v ok i with fin-eq (hash k) i
  ... | yes refl =
    subst (All (λ e → hash (fst e) ≡ hash k))
          (sym (get-modify-same (hash k) (insertB k v) h))
          (insertB-all k v (get h (hash k)) refl (ok (hash k)))
  ... | no d =
    subst (All (λ e → hash (fst e) ≡ i))
          (sym (get-modify-other (hash k) i (insertB k v) h d)) (ok i)

  delete-in-place : ∀ h k → InPlace h → InPlace (delete k h)
  delete-in-place h k ok i with fin-eq (hash k) i
  ... | yes refl =
    subst (All (λ e → hash (fst e) ≡ hash k))
          (sym (get-modify-same (hash k) (deleteB k) h))
          (deleteB-all k (get h (hash k)) (ok (hash k)))
  ... | no d =
    subst (All (λ e → hash (fst e) ≡ i))
          (sym (get-modify-other (hash k) i (deleteB k) h d)) (ok i)

  ----------------------------------------------------------------------
  -- Equivalence with an association-list model

  data Op : Set where
    put : Nat → A → Op
    del : Nat → Op

  run : List Op → Map
  run []            = empty
  run (put k v ∷ os) = insert k v (run os)
  run (del k ∷ os)   = delete k (run os)

  -- The model: the newest binding first, deletion removes all bindings.
  Model : Set
  Model = List (Nat × A)

  runM : List Op → Model
  runM []             = []
  runM (put k v ∷ os) = (k , v) ∷ runM os
  runM (del k ∷ os)   = deleteB k (runM os)

  run-in-place : ∀ os → InPlace (run os)
  run-in-place []             = empty-in-place
  run-in-place (put k v ∷ os) = insert-in-place (run os) k v (run-in-place os)
  run-in-place (del k ∷ os)   = delete-in-place (run os) k (run-in-place os)

  equivalent : ∀ os k → lookup (run os) k ≡ lookupB k (runM os)
  equivalent []             k = lookup-empty k
  equivalent (put j v ∷ os) k with nat-eq k j
  ... | yes refl = lookup-insert-same (run os) k v
  ... | no ne    = trans (lookup-insert-other (run os) j k v ne) (equivalent os k)
  equivalent (del j ∷ os)   k with nat-eq k j
  ... | yes refl = trans (lookup-delete-same (run os) k) (sym (deleteB-same k (runM os)))
  ... | no ne    =
    trans (lookup-delete-other (run os) j k ne)
          (trans (equivalent os k) (sym (deleteB-other j k (runM os) ne)))

------------------------------------------------------------------------
-- Four buckets, hashing by the remainder modulo 4

hash4 : Nat → Fin 4
hash4 (suc (suc (suc (suc k)))) = hash4 k
hash4 0 = fzero
hash4 1 = fsuc fzero
hash4 2 = fsuc (fsuc fzero)
hash4 3 = fsuc (fsuc (fsuc fzero))

module Names = HashMap Nat 4 hash4

-- The newest operation comes first.
ops : List Names.Op
ops = Names.put 1 10 ∷ Names.put 5 50 ∷ Names.del 9 ∷ Names.put 9 90 ∷
      Names.put 13 130 ∷ Names.put 2 20 ∷ []

-- Keys 1, 5, 9 and 13 collide in one bucket.
collisions : get (Names.run ops) (fsuc fzero) ≡
             (13 , 130) ∷ (5 , 50) ∷ (1 , 10) ∷ []
collisions = refl

lookups : Names.lookup (Names.run ops) 5 ≡ just 50
lookups = refl

deleted : Names.lookup (Names.run ops) 9 ≡ nothing
deleted = refl
