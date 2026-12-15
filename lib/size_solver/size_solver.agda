{-# OPTIONS --safe --without-K #-}

module size_solver where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (zero; suc; _+_; _<_; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)

open import size_solver_labels public
  using ( Cmp; _∘_; ∘-identityˡ; ∘-identityʳ; ∘-assoc; ∘-comm; weight
        ; strict-is-predecessor; _++_; rev-append; rev-append-suffix
        ; undo-rev-append; collect-forward; collect-reversed; cong; trans
        ; collect-invariant; collect-equivalent; module Labels; lt; le )

------------------------------------------------------------------------
-- The constraint graph

-- A graph is a list of edges between numbered nodes, and a valuation
-- assigns a finite size to each node. insert keeps one edge per pair
-- as the meet of those inserted, transitive_closure adds composites,
-- and negative_loop looks for a negative self-loop. The Hashtbl order
-- in size_solver.ml does not matter: satisfaction is per edge.
module Graphs where
  open Labels using
    (Label; Holds; meet; compose; negative; meet-sound; compose-sound; self-loop;
     _×_; _,_; _⇔_; equivalence; ⊥; ¬_; sym)

  record Edge : Set where
    constructor edge
    field
      source target : ℕ
      lab : Label

  Satisfied : (ℕ → ℕ) → Edge → Set
  Satisfied ρ (edge s t l) = Holds l (ρ s) (ρ t)

  infixr 5 _∷_
  data All {A : Set} (P : A → Set) : List A → Set where
    [] : All P []
    _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

  Sat : (ℕ → ℕ) → List Edge → Set
  Sat ρ = All (Satisfied ρ)

  and : Bool → Bool → Bool
  and true b = b
  and false b = false

  or : Bool → Bool → Bool
  or true b = true
  or false b = b

  and-left : ∀ {a b} → and a b ≡ true → a ≡ true
  and-left {true} h = refl

  and-right : ∀ {a b} → and a b ≡ true → b ≡ true
  and-right {true} h = h

  ==-sound : ∀ a b → (a == b) ≡ true → a ≡ b
  ==-sound zero zero h = refl
  ==-sound (suc a) (suc b) h = cong suc (==-sound a b h)

  ----------------------------------------------------------------------
  -- lookup and insert

  lookup : ℕ → ℕ → List Edge → Maybe Label
  lookup s t [] = nothing
  lookup s t (edge s' t' l ∷ es) with and (s' == s) (t' == t)
  ... | true = just l
  ... | false = lookup s t es

  lookup-sound : ∀ ρ s t g l → lookup s t g ≡ just l → Sat ρ g → Holds l (ρ s) (ρ t)
  lookup-sound ρ s t (edge s' t' l' ∷ es) l h (e ∷ rest)
    with and (s' == s) (t' == t) in hit
  ... | true with ==-sound s' s (and-left hit) | ==-sound t' t (and-right hit) | h
  ...   | refl | refl | refl = e
  lookup-sound ρ s t (edge s' t' l' ∷ es) l h (e ∷ rest)
      | false = lookup-sound ρ s t es l h rest

  insert : ℕ → ℕ → Label → List Edge → List Edge
  insert s t l [] = edge s t l ∷ []
  insert s t l (edge s' t' l' ∷ es) with and (s' == s) (t' == t)
  ... | true = edge s' t' (meet l' l) ∷ es
  ... | false = edge s' t' l' ∷ insert s t l es

  -- Inserting an edge adds exactly its constraint to the models.
  insert-sat : ∀ ρ s t l g → Sat ρ (insert s t l g) ⇔ (Sat ρ g × Holds l (ρ s) (ρ t))
  insert-sat ρ s t l [] =
    equivalence (λ { (h ∷ []) → [] , h }) (λ { ([] , h) → h ∷ [] })
  insert-sat ρ s t l (edge s' t' l' ∷ es) with and (s' == s) (t' == t) in hit
  ... | true with ==-sound s' s (and-left hit) | ==-sound t' t (and-right hit)
  ...   | refl | refl = equivalence to from
    where
    to : Sat ρ (edge s t (meet l' l) ∷ es) → Sat ρ (edge s t l' ∷ es) × Holds l (ρ s) (ρ t)
    to (h ∷ rest) with _⇔_.to (meet-sound l' l (ρ s) (ρ t)) h
    ... | old , new = (old ∷ rest) , new
    from : Sat ρ (edge s t l' ∷ es) × Holds l (ρ s) (ρ t) → Sat ρ (edge s t (meet l' l) ∷ es)
    from ((old ∷ rest) , new) = _⇔_.from (meet-sound l' l (ρ s) (ρ t)) (old , new) ∷ rest
  insert-sat ρ s t l (edge s' t' l' ∷ es) | false = equivalence to from
    where
    to : Sat ρ (edge s' t' l' ∷ insert s t l es) → Sat ρ (edge s' t' l' ∷ es) × Holds l (ρ s) (ρ t)
    to (h ∷ rest) with _⇔_.to (insert-sat ρ s t l es) rest
    ... | rest' , new = (h ∷ rest') , new
    from : Sat ρ (edge s' t' l' ∷ es) × Holds l (ρ s) (ρ t) → Sat ρ (edge s' t' l' ∷ insert s t l es)
    from ((h ∷ rest) , new) = h ∷ _⇔_.from (insert-sat ρ s t l es) (rest , new)

  -- List.iter insert, as in graph_of_constraints and each closure step.
  insert-all : List Edge → List Edge → List Edge
  insert-all [] g = g
  insert-all (edge s t l ∷ es) g = insert-all es (insert s t l g)

  insert-all-sat : ∀ ρ es g → Sat ρ (insert-all es g) ⇔ (Sat ρ g × Sat ρ es)
  insert-all-sat ρ [] g = equivalence (λ h → h , []) (λ { (h , []) → h })
  insert-all-sat ρ (edge s t l ∷ es) g = equivalence to from
    where
    to : Sat ρ (insert-all es (insert s t l g)) → Sat ρ g × Sat ρ (edge s t l ∷ es)
    to h with _⇔_.to (insert-all-sat ρ es (insert s t l g)) h
    ... | inserted , rest with _⇔_.to (insert-sat ρ s t l g) inserted
    ...   | old , new = old , (new ∷ rest)
    from : Sat ρ g × Sat ρ (edge s t l ∷ es) → Sat ρ (insert-all es (insert s t l g))
    from (old , (new ∷ rest)) =
      _⇔_.from (insert-all-sat ρ es (insert s t l g))
        (_⇔_.from (insert-sat ρ s t l g) (old , new) , rest)

  -- graph_of_constraints has the models of its edges.
  graph-of-edges : ∀ ρ es → Sat ρ (insert-all es []) ⇔ Sat ρ es
  graph-of-edges ρ es = equivalence
    (λ h → _×_.snd (_⇔_.to (insert-all-sat ρ es []) h))
    (λ h → _⇔_.from (insert-all-sat ρ es []) ([] , h))

  ----------------------------------------------------------------------
  -- transitive_closure

  concat-map : {A B : Set} → (A → List B) → List A → List B
  concat-map f [] = []
  concat-map f (x ∷ xs) = f x ++ concat-map f xs

  filter-map : {A B : Set} → (A → Maybe B) → List A → List B
  filter-map f [] = []
  filter-map f (x ∷ xs) with f x
  ... | nothing = filter-map f xs
  ... | just y = y ∷ filter-map f xs

  all-++ : ∀ {A : Set} {P : A → Set} xs ys → All P xs → All P ys → All P (xs ++ ys)
  all-++ [] ys [] q = q
  all-++ (x ∷ xs) ys (p ∷ ps) q = p ∷ all-++ xs ys ps q

  all-concat-map : ∀ {A B : Set} {P : B → Set} (f : A → List B) xs →
    (∀ x → All P (f x)) → All P (concat-map f xs)
  all-concat-map f [] h = []
  all-concat-map f (x ∷ xs) h = all-++ (f x) (concat-map f xs) (h x) (all-concat-map f xs h)

  data Optional {B : Set} (P : B → Set) : Maybe B → Set where
    absent : Optional P nothing
    present : ∀ {y} → P y → Optional P (just y)

  all-filter-map : ∀ {A B : Set} {P : B → Set} (f : A → Maybe B) xs →
    (∀ x → Optional P (f x)) → All P (filter-map f xs)
  all-filter-map f [] h = []
  all-filter-map f (x ∷ xs) h with f x | h x
  ... | nothing | absent = all-filter-map f xs h
  ... | just y | present p = p ∷ all-filter-map f xs h

  -- The edges one step adds through via, read from the graph before
  -- the step, as in the List.concat_map of transitive_closure.
  composite : Label → ℕ → ℕ → Maybe Label → Maybe Edge
  composite first s t nothing = nothing
  composite first s t (just second) = just (edge s t (compose first second))

  from-source : List Edge → ℕ → List ℕ → ℕ → Maybe Label → List Edge
  from-source g via all s nothing = []
  from-source g via all s (just first) =
    filter-map (λ t → composite first s t (lookup via t g)) all

  added : List Edge → ℕ → List ℕ → List Edge
  added g via all = concat-map (λ s → from-source g via all s (lookup s via g)) all

  added-sound : ∀ ρ g via all → Sat ρ g → Sat ρ (added g via all)
  added-sound ρ g via all sat = all-concat-map _ all source
    where
    second : ∀ s first → Holds first (ρ s) (ρ via) → ∀ t m →
      (∀ l → m ≡ just l → Holds l (ρ via) (ρ t)) →
      Optional (Satisfied ρ) (composite first s t m)
    second s first h t nothing k = absent
    second s first h t (just l) k =
      present (compose-sound first l (ρ s) (ρ via) (ρ t) h (k l refl))
    sources : ∀ s m → (∀ l → m ≡ just l → Holds l (ρ s) (ρ via)) →
      Sat ρ (from-source g via all s m)
    sources s nothing k = []
    sources s (just first) k = all-filter-map _ all (λ t →
      second s first (k first refl) t (lookup via t g)
        (λ l e → lookup-sound ρ via t g l e sat))
    source : ∀ s → Sat ρ (from-source g via all s (lookup s via g))
    source s = sources s (lookup s via g) (λ l e → lookup-sound ρ s via g l e sat)

  step : List ℕ → List Edge → ℕ → List Edge
  step all g via = insert-all (added g via all) g

  -- transitive_closure reads the node list once, then visits each node.
  closure-from : List ℕ → List ℕ → List Edge → List Edge
  closure-from all [] g = g
  closure-from all (via ∷ vias) g = closure-from all vias (step all g via)

  transitive-closure : List ℕ → List Edge → List Edge
  transitive-closure all g = closure-from all all g

  step-sat : ∀ ρ all g via → Sat ρ (step all g via) ⇔ Sat ρ g
  step-sat ρ all g via = equivalence
    (λ h → _×_.fst (_⇔_.to (insert-all-sat ρ (added g via all) g) h))
    (λ h → _⇔_.from (insert-all-sat ρ (added g via all) g) (h , added-sound ρ g via all h))

  closure-from-sat : ∀ ρ all vias g → Sat ρ (closure-from all vias g) ⇔ Sat ρ g
  closure-from-sat ρ all [] g = equivalence (λ h → h) (λ h → h)
  closure-from-sat ρ all (via ∷ vias) g = equivalence
    (λ h → _⇔_.to (step-sat ρ all g via) (_⇔_.to (closure-from-sat ρ all vias (step all g via)) h))
    (λ h → _⇔_.from (closure-from-sat ρ all vias (step all g via)) (_⇔_.from (step-sat ρ all g via) h))

  -- The closure has exactly the models of the original graph, for any
  -- list of intermediate nodes.
  closure-sat : ∀ ρ all g → Sat ρ (transitive-closure all g) ⇔ Sat ρ g
  closure-sat ρ all g = closure-from-sat ρ all all g

  ----------------------------------------------------------------------
  -- negative_loop

  negative-loop : List Edge → Bool
  negative-loop [] = false
  negative-loop (edge s t l ∷ es) = or (and (s == t) (negative l)) (negative-loop es)

  bool-clash : false ≡ true → ⊥
  bool-clash ()

  negative-loop-unsat : ∀ ρ g → negative-loop g ≡ true → ¬ Sat ρ g
  negative-loop-unsat ρ (edge s t l ∷ es) h (e ∷ rest) with and (s == t) (negative l) in loop
  ... | true with ==-sound s t (and-left loop)
  ...   | refl = bool-clash (trans (sym (_⇔_.to (self-loop l (ρ s)) e)) (and-right loop))
  negative-loop-unsat ρ (edge s t l ∷ es) h (e ∷ rest) | false = negative-loop-unsat ρ es h rest

  -- Hence the Error of hypothesis_graph and constraint_graph after
  -- transitive_closure finds no assignment of finite sizes.
  closure-negative-loop : ∀ ρ all g → negative-loop (transitive-closure all g) ≡ true → ¬ Sat ρ g
  closure-negative-loop ρ all g h sat =
    negative-loop-unsat ρ (transitive-closure all g) h (_⇔_.from (closure-sat ρ all g) sat)
