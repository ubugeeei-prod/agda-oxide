module Example where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

-- Keys are bit strings. A binary trie stores the value for the key that ends
-- at a node, and follows `false` to the left and `true` to the right.
Key : Set
Key = List Bool

data Trie (A : Set) : Set where
  empty : Trie A
  node  : Maybe A → Trie A → Trie A → Trie A

-- Views of a node. The empty trie behaves like a node with nothing in it.
value : ∀ {A} → Trie A → Maybe A
value empty        = nothing
value (node x _ _) = x

left right : ∀ {A} → Trie A → Trie A
left empty         = empty
left (node _ l _)  = l
right empty        = empty
right (node _ _ r) = r

-- Lookup follows one branch per bit.
lookup : ∀ {A} → Key → Trie A → Maybe A
lookup []           t = value t
lookup (false ∷ k)  t = lookup k (left t)
lookup (true  ∷ k)  t = lookup k (right t)

-- Insertion rebuilds the path to the key and shares everything else.
insert : ∀ {A} → Key → A → Trie A → Trie A
insert []          v t = node (just v) (left t) (right t)
insert (false ∷ k) v t = node (value t) (insert k v (left t)) (right t)
insert (true  ∷ k) v t = node (value t) (left t) (insert k v (right t))

-- The empty trie binds no key.
lookup-empty : ∀ {A} (k : Key) → lookup {A} k empty ≡ nothing
lookup-empty []          = refl
lookup-empty (false ∷ k) = lookup-empty k
lookup-empty (true  ∷ k) = lookup-empty k

-- Looking up the key just inserted finds the new value.
lookup-insert : ∀ {A} (k : Key) (v : A) (t : Trie A) → lookup k (insert k v t) ≡ just v
lookup-insert []          v t = refl
lookup-insert (false ∷ k) v t = lookup-insert k v (left t)
lookup-insert (true  ∷ k) v t = lookup-insert k v (right t)

-- Inserting one key leaves every other key's binding unchanged.
∷-injective : ∀ {b : Bool} {k k′ : Key} → ¬ (b ∷ k ≡ b ∷ k′) → ¬ (k ≡ k′)
∷-injective ne eq = ne (cong (_ ∷_) eq)

lookup-insert-other : ∀ {A} (k k′ : Key) (v : A) (t : Trie A) →
                      ¬ (k ≡ k′) → lookup k′ (insert k v t) ≡ lookup k′ t
lookup-insert-other []          []           v t ne = ⊥-elim (ne refl)
lookup-insert-other []          (false ∷ k′) v t ne = refl
lookup-insert-other []          (true  ∷ k′) v t ne = refl
lookup-insert-other (false ∷ k) []           v t ne = refl
lookup-insert-other (true  ∷ k) []           v t ne = refl
lookup-insert-other (false ∷ k) (false ∷ k′) v t ne =
  lookup-insert-other k k′ v (left t) (∷-injective ne)
lookup-insert-other (false ∷ k) (true  ∷ k′) v t ne = refl
lookup-insert-other (true  ∷ k) (false ∷ k′) v t ne = refl
lookup-insert-other (true  ∷ k) (true  ∷ k′) v t ne =
  lookup-insert-other k k′ v (right t) (∷-injective ne)

-- A later insertion of the same key overrides an earlier one.
lookup-insert-insert : ∀ {A} (k k′ : Key) (v w : A) (t : Trie A) → k ≡ k′ →
                       lookup k′ (insert k w (insert k v t)) ≡ just w
lookup-insert-insert k .k v w t refl = lookup-insert k w (insert k v t)

-- A small dictionary from bit strings to numbers.
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

fromList : ∀ {A} → List (Key × A) → Trie A
fromList []             = empty
fromList ((k , v) ∷ kvs) = insert k v (fromList kvs)

codes : Trie Nat
codes = fromList (((true ∷ false ∷ []) , 2) ∷ ((true ∷ true ∷ []) , 3) ∷ ((false ∷ []) , 0) ∷ [])

two : lookup (true ∷ false ∷ []) codes ≡ just 2
two = refl

missing : lookup (true ∷ []) codes ≡ nothing
missing = refl
