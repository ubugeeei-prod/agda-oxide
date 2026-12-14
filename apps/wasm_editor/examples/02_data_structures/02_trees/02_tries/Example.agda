module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Logic and equality

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

infixr 1 _⊎_

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

infixr 4 _,_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

just≢nothing : ∀ {A : Set} {v : A} → ¬ (nothing ≡ just v)
just≢nothing ()

------------------------------------------------------------------------
-- Binary tries
--
-- Keys are bit strings. A node stores the value of the key that ends there,
-- and follows `false` to the left and `true` to the right.

Key : Set
Key = List Bool

data Trie (A : Set) : Set where
  empty : Trie A
  node  : Maybe A → Trie A → Trie A → Trie A

module _ {A : Set} where

  -- Views of a node. The empty trie behaves like a node with nothing in it.
  value : Trie A → Maybe A
  value empty        = nothing
  value (node x _ _) = x

  left right : Trie A → Trie A
  left empty         = empty
  left (node _ l _)  = l
  right empty        = empty
  right (node _ _ r) = r

  -- A node with no value and no children collapses to `empty`, so deleting
  -- keys does not leave dead branches behind.
  node? : Maybe A → Trie A → Trie A → Trie A
  node? (just x) l r                      = node (just x) l r
  node? nothing  empty empty              = empty
  node? nothing  empty r@(node _ _ _)     = node nothing empty r
  node? nothing  l@(node _ _ _) r         = node nothing l r

  ----------------------------------------------------------------------
  -- Operations

  lookup : Key → Trie A → Maybe A
  lookup []          t = value t
  lookup (false ∷ k) t = lookup k (left t)
  lookup (true  ∷ k) t = lookup k (right t)

  -- Insertion rebuilds the path to the key and shares everything else.
  insert : Key → A → Trie A → Trie A
  insert []          v t = node (just v) (left t) (right t)
  insert (false ∷ k) v t = node (value t) (insert k v (left t)) (right t)
  insert (true  ∷ k) v t = node (value t) (left t) (insert k v (right t))

  -- Deletion rebuilds the path with the pruning constructor.
  delete : Key → Trie A → Trie A
  delete []          t = node? nothing (left t) (right t)
  delete (false ∷ k) t = node? (value t) (delete k (left t)) (right t)
  delete (true  ∷ k) t = node? (value t) (left t) (delete k (right t))

  -- Two tries are equivalent when they bind every key alike.
  _≈_ : Trie A → Trie A → Set
  t ≈ u = ∀ k → lookup k t ≡ lookup k u

  infix 4 _≈_

  ----------------------------------------------------------------------
  -- The pruning constructor does not change any binding

  lookup-node? : ∀ x l r k → lookup k (node? x l r) ≡ lookup k (node x l r)
  lookup-node? (just x) l r k                       = refl
  lookup-node? nothing empty empty []               = refl
  lookup-node? nothing empty empty (false ∷ k)      = refl
  lookup-node? nothing empty empty (true  ∷ k)      = refl
  lookup-node? nothing empty (node _ _ _) k         = refl
  lookup-node? nothing (node _ _ _) r k             = refl

  ----------------------------------------------------------------------
  -- Lookup laws

  lookup-empty : ∀ k → lookup k empty ≡ nothing
  lookup-empty []          = refl
  lookup-empty (false ∷ k) = lookup-empty k
  lookup-empty (true  ∷ k) = lookup-empty k

  ∷-injective : ∀ {b : Bool} {k k′ : Key} → ¬ (b ∷ k ≡ b ∷ k′) → ¬ (k ≡ k′)
  ∷-injective ne eq = ne (cong (_ ∷_) eq)

  -- Insert, then look up the same key or another one.
  lookup-insert : ∀ k v t → lookup k (insert k v t) ≡ just v
  lookup-insert []          v t = refl
  lookup-insert (false ∷ k) v t = lookup-insert k v (left t)
  lookup-insert (true  ∷ k) v t = lookup-insert k v (right t)

  lookup-insert-other : ∀ k k′ v t → ¬ (k ≡ k′) → lookup k′ (insert k v t) ≡ lookup k′ t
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

  -- Delete, then look up the same key or another one.
  lookup-delete : ∀ k t → lookup k (delete k t) ≡ nothing
  lookup-delete [] t = lookup-node? nothing (left t) (right t) []
  lookup-delete (false ∷ k) t =
    trans (lookup-node? (value t) (delete k (left t)) (right t) (false ∷ k))
          (lookup-delete k (left t))
  lookup-delete (true ∷ k) t =
    trans (lookup-node? (value t) (left t) (delete k (right t)) (true ∷ k))
          (lookup-delete k (right t))

  lookup-delete-other : ∀ k k′ t → ¬ (k ≡ k′) → lookup k′ (delete k t) ≡ lookup k′ t
  lookup-delete-other []          []           t ne = ⊥-elim (ne refl)
  lookup-delete-other []          (false ∷ k′) t ne =
    lookup-node? nothing (left t) (right t) (false ∷ k′)
  lookup-delete-other []          (true ∷ k′)  t ne =
    lookup-node? nothing (left t) (right t) (true ∷ k′)
  lookup-delete-other (false ∷ k) []           t ne =
    lookup-node? (value t) (delete k (left t)) (right t) []
  lookup-delete-other (true  ∷ k) []           t ne =
    lookup-node? (value t) (left t) (delete k (right t)) []
  lookup-delete-other (false ∷ k) (false ∷ k′) t ne =
    trans (lookup-node? (value t) (delete k (left t)) (right t) (false ∷ k′))
          (lookup-delete-other k k′ (left t) (∷-injective ne))
  lookup-delete-other (false ∷ k) (true  ∷ k′) t ne =
    lookup-node? (value t) (delete k (left t)) (right t) (true ∷ k′)
  lookup-delete-other (true  ∷ k) (false ∷ k′) t ne =
    lookup-node? (value t) (left t) (delete k (right t)) (false ∷ k′)
  lookup-delete-other (true  ∷ k) (true  ∷ k′) t ne =
    trans (lookup-node? (value t) (left t) (delete k (right t)) (true ∷ k′))
          (lookup-delete-other k k′ (right t) (∷-injective ne))

  ----------------------------------------------------------------------
  -- Map laws, stated up to equivalence

  -- Decidable equality of keys, to split on whether two keys coincide.
  data Dec (P : Set) : Set where
    yes : P → Dec P
    no  : ¬ P → Dec P

  _≟_ : (k k′ : Key) → Dec (k ≡ k′)
  []          ≟ []           = yes refl
  []          ≟ (_ ∷ _)      = no (λ ())
  (_ ∷ _)     ≟ []           = no (λ ())
  (false ∷ k) ≟ (true  ∷ k′) = no (λ ())
  (true  ∷ k) ≟ (false ∷ k′) = no (λ ())
  (false ∷ k) ≟ (false ∷ k′) with k ≟ k′
  ... | yes refl = yes refl
  ... | no ne    = no (λ { refl → ne refl })
  (true  ∷ k) ≟ (true  ∷ k′) with k ≟ k′
  ... | yes refl = yes refl
  ... | no ne    = no (λ { refl → ne refl })

  -- A second insertion of the same key overrides the first.
  insert-insert : ∀ k v w t → insert k w (insert k v t) ≈ insert k w t
  insert-insert k v w t k′ with k ≟ k′
  ... | yes refl = trans (lookup-insert k w _) (sym (lookup-insert k w t))
  ... | no ne    = trans (lookup-insert-other k k′ w _ ne)
                     (trans (lookup-insert-other k k′ v t ne)
                            (sym (lookup-insert-other k k′ w t ne)))

  -- Insertions of different keys commute.
  insert-comm : ∀ k k′ v w t → ¬ (k ≡ k′) →
                insert k v (insert k′ w t) ≈ insert k′ w (insert k v t)
  insert-comm k k′ v w t ne j with k ≟ j | k′ ≟ j
  ... | yes refl | yes refl = ⊥-elim (ne refl)
  ... | yes refl | no ne′   =
    trans (lookup-insert k v _)
          (sym (trans (lookup-insert-other k′ k w _ ne′) (lookup-insert k v t)))
  ... | no ne″  | yes refl =
    trans (lookup-insert-other k k′ v _ ne″)
          (trans (lookup-insert k′ w t) (sym (lookup-insert k′ w _)))
  ... | no ne″  | no ne′   =
    trans (lookup-insert-other k j v _ ne″)
          (trans (lookup-insert-other k′ j w t ne′)
                 (sym (trans (lookup-insert-other k′ j w _ ne′)
                             (lookup-insert-other k j v t ne″))))

  -- Deleting a key forgets any value just inserted under it.
  delete-insert : ∀ k v t → delete k (insert k v t) ≈ delete k t
  delete-insert k v t j with k ≟ j
  ... | yes refl = trans (lookup-delete k _) (sym (lookup-delete k t))
  ... | no ne    = trans (lookup-delete-other k j _ ne)
                     (trans (lookup-insert-other k j v t ne)
                            (sym (lookup-delete-other k j t ne)))

  -- Reinserting the value a key already has changes nothing.
  insert-lookup : ∀ k v t → lookup k t ≡ just v → insert k v t ≈ t
  insert-lookup k v t p j with k ≟ j
  ... | yes refl = trans (lookup-insert k v t) (sym p)
  ... | no ne    = lookup-insert-other k j v t ne

  -- Deleting an absent key changes nothing.
  delete-absent : ∀ k t → lookup k t ≡ nothing → delete k t ≈ t
  delete-absent k t p j with k ≟ j
  ... | yes refl = trans (lookup-delete k t) (sym p)
  ... | no ne    = lookup-delete-other k j t ne

  -- Pruning makes deletion exact: removing the only key gives back `empty`.
  delete-singleton : ∀ k v → delete k (insert k v empty) ≡ empty
  delete-singleton []          v = refl
  delete-singleton (false ∷ k) v rewrite delete-singleton k v = refl
  delete-singleton (true  ∷ k) v rewrite delete-singleton k v = refl

------------------------------------------------------------------------
-- Listing the bindings

infixr 5 _++_
infix  4 _∈_

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

map : ∀ {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

length : ∀ {A : Set} → List A → Nat
length []       = zero
length (_ ∷ xs) = suc (length xs)

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

module _ {A : Set} where

  ∈-++ˡ : ∀ {x : A} {xs ys} → x ∈ xs → x ∈ xs ++ ys
  ∈-++ˡ here      = here
  ∈-++ˡ (there p) = there (∈-++ˡ p)

  ∈-++ʳ : ∀ {x : A} xs {ys} → x ∈ ys → x ∈ xs ++ ys
  ∈-++ʳ []       p = p
  ∈-++ʳ (_ ∷ xs) p = there (∈-++ʳ xs p)

  ∈-++⁻ : ∀ {x : A} xs {ys} → x ∈ xs ++ ys → x ∈ xs ⊎ x ∈ ys
  ∈-++⁻ []       p         = inj₂ p
  ∈-++⁻ (_ ∷ xs) here      = inj₁ here
  ∈-++⁻ (_ ∷ xs) (there p) with ∈-++⁻ xs p
  ... | inj₁ q = inj₁ (there q)
  ... | inj₂ q = inj₂ q

∈-map⁺ : ∀ {A B : Set} (f : A → B) {x xs} → x ∈ xs → f x ∈ map f xs
∈-map⁺ f here      = here
∈-map⁺ f (there p) = there (∈-map⁺ f p)

∈-map⁻ : ∀ {A B : Set} (f : A → B) {y} xs → y ∈ map f xs → Σ A (λ x → (x ∈ xs) × (y ≡ f x))
∈-map⁻ f (x ∷ xs) here      = x , here , refl
∈-map⁻ f (x ∷ xs) (there p) with ∈-map⁻ f xs p
... | x′ , q , e = x′ , there q , e

module _ {A : Set} where

  Binding : Set
  Binding = Key × A

  under : Bool → Binding → Binding
  under b (k , v) = (b ∷ k) , v

  here? : Maybe A → List Binding
  here? nothing  = []
  here? (just v) = ([] , v) ∷ []

  -- The bindings in key order: the root, then the left and right subtries.
  toList : Trie A → List Binding
  toList empty        = []
  toList (node x l r) = here? x ++ map (under false) (toList l) ++ map (under true) (toList r)

  size : Trie A → Nat
  size t = length (toList t)

  -- Every listed binding is a binding of the trie...
  toList-sound : ∀ t {k v} → (k , v) ∈ toList t → lookup k t ≡ just v
  toList-sound empty ()
  toList-sound (node x l r) p with ∈-++⁻ (here? x) p
  toList-sound (node (just v) l r) p | inj₁ here = refl
  toList-sound (node x l r) p | inj₂ q with ∈-++⁻ (map (under false) (toList l)) q
  ... | inj₁ q′ with ∈-map⁻ (under false) (toList l) q′
  ... | _ , m , refl = toList-sound l m
  toList-sound (node x l r) p | inj₂ q | inj₂ q′ with ∈-map⁻ (under true) (toList r) q′
  ... | _ , m , refl = toList-sound r m

  -- ...and every binding of the trie is listed.
  toList-complete : ∀ t k {v} → lookup k t ≡ just v → (k , v) ∈ toList t
  toList-complete empty k p = ⊥-elim (just≢nothing (trans (sym (lookup-empty k)) p))
  toList-complete (node (just v) l r) [] refl = here
  toList-complete (node nothing l r) [] ()
  toList-complete (node x l r) (false ∷ k) p =
    ∈-++ʳ (here? x) (∈-++ˡ (∈-map⁺ (under false) (toList-complete l k p)))
  toList-complete (node x l r) (true ∷ k) p =
    ∈-++ʳ (here? x) (∈-++ʳ (map (under false) (toList l))
                         (∈-map⁺ (under true) (toList-complete r k p)))

------------------------------------------------------------------------
-- A small dictionary from bit strings to numbers

fromList : ∀ {A : Set} → List (Key × A) → Trie A
fromList []              = empty
fromList ((k , v) ∷ kvs) = insert k v (fromList kvs)

b10 b11 b0 b1 : Key
b10 = true ∷ false ∷ []
b11 = true ∷ true ∷ []
b0  = false ∷ []
b1  = true ∷ []

codes : Trie Nat
codes = fromList ((b10 , 2) ∷ (b11 , 3) ∷ (b0 , 0) ∷ [])

two : lookup b10 codes ≡ just 2
two = refl

missing : lookup b1 codes ≡ nothing
missing = refl

in-order : toList codes ≡ (b0 , 0) ∷ (b10 , 2) ∷ (b11 , 3) ∷ []
in-order = refl

three-keys : size codes ≡ 3
three-keys = refl

shrinks : size (delete b11 codes) ≡ 2
shrinks = refl

-- Deleting every key prunes the trie back to `empty`.
cleared : delete b0 (delete b11 (delete b10 codes)) ≡ empty
cleared = refl
