{-# OPTIONS --safe --without-K #-}

module clauses where

open import Agda.Builtin.Nat using (zero; suc; _+_; _*_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)

open import clauses_refinement public
  using (module RepeatedAfterRefinement; module AliasedEvidence; Pair; pair;
         using-pair; using-pair-β; At; at; forced-name; forced-name-β;
         module TrailingArguments; _++_; size; _⟨_⟩; fields-first;
         earlier-shifted; size-++; no-fields)
open import clauses_reachable_rows public
  using (module OwnContext; module UnaryPoint; module NestedOwner)
open import clauses_proof_elimination public
  using (module SquareSplit; module DependentCoverage)
open import clauses_literals public
  using (module LiteralCoverage; module MixedCoverage; module MixedExamples)

module SplitOrder where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.Nat using (_==_)
  open import Agda.Builtin.Sigma using (Σ; _,_)
  open import clauses_branches public
    using (_×_; Pat; var; pcon; Val; neutral; vcon; Cell; Row; _∧_; match; matches;
           all; pair-holds; Result; matched; no-match; stuck; out-of-fuel;
           first-match; locate; cut; Mode; in-place; append; place; zip-exact; vars;
           Split; mismatch; unchanged; fields; split-pair; Step; dropped; kept;
           step-row; step; neutrals; set-value; eta; eval; ⊤′; ⊥′; none; some; raised;
           checked; q; is-q; h; checked-false; open-stuck; open-append; known-field;
           closed; closed-all; pair-closed; rows-closed; _⊎_; inj₁; inj₂; ⊥; ∧-false;
           ∧-assoc; ∧-comm; ∧-left; ∧-right; cong; trans; sym; all-++; cut-sound;
           all-place; all-cut; vars-hold; vars-closed; zip-none; zip-holds;
           zip-closed; SplitSpec; mismatch-spec; unchanged-spec; fields-spec;
           split-spec; StepSpec; dropped-spec; kept-spec; keep-closed; step-spec;
           step-first; step-closed; locate-none; locate-closed; first-closed;
           closed-first-match; pat-size; pats-size; cells-size; rows-size; _≤_; z≤n;
           s≤s; ≤-refl; ≤-trans; ≤-step; ≡-≤; +-suc; +-zero; +-comm; +-mono; cells-++;
           place-size; cut-size; vars-size; zip-size)


  data IsCon : Pat → Set where
    is-con : ∀ {c ps} → IsCon (pcon c ps)

  -- How a split pair's fields compare with its pattern.
  data SplitSize (p : Pat) (v : Val) : Split → Set where
    mismatch-size : SplitSize p v mismatch
    unchanged-size : v ≡ neutral → SplitSize p v unchanged
    fields-size : ∀ {zs} → cells-size zs ≤ pat-size p →
      (IsCon p → suc (cells-size zs) ≤ pat-size p) → SplitSize p v (fields zs)

  split-size : ∀ p v → SplitSize p v (split-pair p v)
  split-size var neutral = unchanged-size refl
  split-size (pcon c ps) neutral = unchanged-size refl
  split-size var (vcon d ws) =
    fields-size (≡-≤ (vars-size ws)) (λ ())
  split-size (pcon c ps) (vcon d ws) with c == d
  ... | false = mismatch-size
  ... | true with zip-exact ps ws in at
  ...   | nothing = mismatch-size
  ...   | just zs =
    fields-size (≤-step (≡-≤ (zip-size ps ws at))) (λ _ → s≤s (≡-≤ (zip-size ps ws at)))

  -- The row's split cell holds a constructor pattern and a constructor value.
  record Opened (i : ℕ) (xs : List Cell) : Set where
    constructor opened
    field
      {pre post} : List Cell
      {c d} : ℕ
      {ps} : List Pat
      {ws} : List Val
      found-cut : cut i xs ≡ just (pre , (pcon c ps , vcon d ws) , post)

  split-cell : Maybe (List Cell × Cell × List Cell) → Cell
  split-cell nothing = (var , neutral)
  split-cell (just (pre , x , post)) = x

  cell-pat : Cell → Pat
  cell-pat (p , v) = p

  cell-val : Cell → Val
  cell-val (p , v) = v

  data StepSize (i : ℕ) (xs : List Cell) : Step → Set where
    dropped-size : StepSize i xs dropped
    kept-size : ∀ {ys} → cells-size ys ≤ cells-size xs →
      (Opened i xs → suc (cells-size ys) ≤ cells-size xs) → StepSize i xs (kept ys)

  step-size : ∀ mode i xs → StepSize i xs (step-row mode i xs)
  step-size mode i xs with cut i xs in at
  ... | nothing = kept-size ≤-refl no-split
    where
    no-split : Opened i xs → suc (cells-size xs) ≤ cells-size xs
    no-split (opened found) with trans (sym at) found
    ... | ()
  ... | just (pre , (p , v) , post) with split-pair p v | split-size p v
  ...   | mismatch | mismatch-size = dropped-size
  ...   | unchanged | unchanged-size v-neutral = kept-size ≤-refl not-neutral
    where
    not-neutral : Opened i xs → suc (cells-size xs) ≤ cells-size xs
    not-neutral (opened found) with trans (sym v-neutral) (cong (λ m → cell-val (split-cell m)) (trans (sym at) found))
    ... | ()
  ...   | fields zs | fields-size fits strictly =
    kept-size
      (≤-trans (≡-≤ (place-size mode pre zs post))
        (≤-trans (+-mono (≤-refl {cells-size pre}) (+-mono fits (≤-refl {cells-size post})))
          (≡-≤ (sym (cut-size i xs at)))))
      shrinks
    where
    shrinks : Opened i xs → suc (cells-size (place mode pre zs post)) ≤ cells-size xs
    shrinks (opened found) with cong (λ m → cell-pat (split-cell m)) (trans (sym at) found)
    ... | refl =
      ≤-trans (≡-≤ (cong suc (place-size mode pre zs post)))
        (≤-trans (≡-≤ (sym (+-suc (cells-size pre) _)))
          (≤-trans (+-mono (≤-refl {cells-size pre})
                      (≤-trans (≡-≤ (cong suc (+-comm (cells-size zs) (cells-size post))))
                        (≤-trans (≡-≤ (sym (+-suc (cells-size post) (cells-size zs))))
                          (≤-trans (+-mono (≤-refl {cells-size post}) (strictly is-con))
                            (≡-≤ (+-comm (cells-size post) _))))))
            (≡-≤ (sym (cut-size i xs at)))))

  -- A matrix step never grows the measure …
  step-le : ∀ mode i rows → rows-size (step mode i rows) ≤ rows-size rows
  step-le mode i [] = z≤n
  step-le mode i ((k , xs) ∷ rows) with step-row mode i xs | step-size mode i xs
  ... | dropped | dropped-size = ≤-trans (step-le mode i rows) (right (cells-size xs))
    where
    right : ∀ a {b} → b ≤ a + b
    right zero = ≤-refl
    right (suc a) = ≤-step (right a)
  ... | kept ys | kept-size fits _ = +-mono fits (step-le mode i rows)

  opened-positive : ∀ {i xs} → Opened i xs → 1 ≤ cells-size xs
  opened-positive {i} {xs} (opened {pre} {post} {ps = ps} found) =
    ≤-trans (s≤s z≤n)
      (≤-trans (+-mono (z≤n {cells-size pre}) (s≤s (z≤n {pats-size ps + cells-size post})))
        (≡-≤ (sym (cut-size i xs found))))

  -- … and shrinks it when the first row's split cell is opened.
  step-lt : ∀ mode i k xs rows → Opened i xs →
    suc (rows-size (step mode i ((k , xs) ∷ rows))) ≤ rows-size ((k , xs) ∷ rows)
  step-lt mode i k xs rows open′ with step-row mode i xs | step-size mode i xs
  ... | dropped | dropped-size =
    +-mono (opened-positive open′) (step-le mode i rows)
  ... | kept ys | kept-size _ strictly = +-mono (strictly open′) (step-le mode i rows)

  -- Eta expansion changes values only.
  set-size : ∀ i w xs → cells-size (set-value i w xs) ≡ cells-size xs
  set-size i w [] = refl
  set-size zero w ((p , v) ∷ xs) = refl
  set-size (suc i) w ((p , v) ∷ xs) = cong (pat-size p +_) (set-size i w xs)

  eta-size : ∀ i w rows → rows-size (eta i w rows) ≡ rows-size rows
  eta-size i w [] = refl
  eta-size i w ((k , xs) ∷ rows) = cong₂+ (set-size i w xs) (eta-size i w rows)
    where
    cong₂+ : ∀ {a b c d} → a ≡ b → c ≡ d → a + c ≡ b + d
    cong₂+ refl refl = refl

  cut-set : ∀ i w xs {pre p v post} → cut i xs ≡ just (pre , (p , v) , post) →
    cut i (set-value i w xs) ≡ just (pre , (p , w) , post)
  cut-set i w [] ()
  cut-set zero w ((p , v) ∷ xs) refl = refl
  cut-set (suc i) w (x ∷ xs) found with cut i xs in at
  cut-set (suc i) w (x ∷ xs) () | nothing
  cut-set (suc i) w (x ∷ xs) refl | just (pre , (p , v) , post) rewrite cut-set i w xs at = refl

  -- The located cell is the one `cut` finds, and it holds a constructor.
  locate-cut : ∀ xs {i x} → locate xs ≡ just (i , x) →
    Σ (List Cell) (λ pre → Σ (List Cell) (λ post → cut i xs ≡ just (pre , x , post)))
  locate-cut [] ()
  locate-cut ((pcon c ps , v) ∷ xs) refl = [] , xs , refl
  locate-cut ((var , v) ∷ xs) found with locate xs in at
  locate-cut ((var , v) ∷ xs) () | nothing
  locate-cut ((var , v) ∷ xs) refl | just (j , y) with locate-cut xs at
  ... | pre , post , cut-at rewrite cut-at = (var , v) ∷ pre , post , refl

  locate-con : ∀ xs {i p v} → locate xs ≡ just (i , (p , v)) → IsCon p
  locate-con [] ()
  locate-con ((pcon c ps , v) ∷ xs) refl = is-con
  locate-con ((var , v) ∷ xs) found with locate xs in at
  locate-con ((var , v) ∷ xs) () | nothing
  locate-con ((var , v) ∷ xs) refl | just (j , (p , w)) = locate-con xs at

  -- With fuel above the measure, evaluation never runs out.
  enough-fuel : ∀ record? mode fuel rows → suc (rows-size rows) ≤ fuel →
    eval record? mode fuel rows ≡ out-of-fuel → ⊥
  enough-fuel record? mode zero rows () out
  enough-fuel record? mode (suc fuel) [] bound ()
  enough-fuel record? mode (suc fuel) ((k , xs) ∷ rows) (s≤s bound) out with locate xs in at
  enough-fuel record? mode (suc fuel) ((k , xs) ∷ rows) (s≤s bound) () | nothing
  ... | just (i , (p , vcon d ws)) with locate-con xs at | locate-cut xs at
  ...   | is-con | pre , post , cut-at =
    enough-fuel record? mode fuel (step mode i ((k , xs) ∷ rows))
      (≤-trans (step-lt mode i k xs rows (opened cut-at)) bound) out
  enough-fuel record? mode (suc fuel) ((k , xs) ∷ rows) (s≤s bound) () | just (i , (var , neutral))
  enough-fuel record? mode (suc fuel) ((k , xs) ∷ rows) (s≤s bound) out | just (i , (pcon c ps , neutral))
    with record? c
  enough-fuel record? mode (suc fuel) ((k , xs) ∷ rows) (s≤s bound) () | just (i , (pcon c ps , neutral)) | false
  ... | true with locate-cut xs at
  ...   | pre , post , cut-at =
    enough-fuel record? mode fuel (step mode i (eta i w ((k , xs) ∷ rows)))
      (≤-trans (step-lt mode i k (set-value i w xs) (eta i w rows) (opened (cut-set i w xs cut-at)))
        (≤-trans (≡-≤ (eta-size i w ((k , xs) ∷ rows))) bound))
      out
    where
    w = vcon c (neutrals ps)

  -- So on closed arguments, fuel one above the measure gives first-match.
  closed-total : ∀ record? mode rows → rows-closed rows ≡ true →
    eval record? mode (suc (rows-size rows)) rows ≡ first-match rows
  closed-total record? mode rows c with closed-first-match record? mode (suc (rows-size rows)) rows c
  ... | inj₁ out with enough-fuel record? mode (suc (rows-size rows)) rows ≤-refl out
  ...   | ()
  closed-total record? mode rows c | inj₂ same = same

  ----------------------------------------------------------------------
  -- A covering split tree leaves no closed value unmatched

  -- Coverage checking compiles the clauses into a split tree and reports a
  -- missing clause when a branch has no rows left. The model below checks a
  -- matrix of patterns against a signature: `ctors T` lists the
  -- constructors of type T with their argument types. A split on the first
  -- column makes one branch per constructor of its type: rows with that
  -- constructor and arity contribute its argument patterns, rows with a
  -- variable contribute one variable per argument, and other rows are
  -- dropped. A branch succeeds when its first row has only variables and
  -- fails when it has no rows. It proves that when the checker succeeds,
  -- every list of closed values of the argument types matches some clause,
  -- so first-match evaluation never reaches a missing case. The model
  -- always splits the first column and uses fuel, so it may reject more than
  -- `clauses.ml` does; rejecting is sound. A type without constructors
  -- splits into no branches, so it needs no clause, as an absurd pattern
  -- says. Absurd pattern syntax, literals, and indices are not modelled;
  -- `Choice` below lets a strategy choose the split column.
  -- This is a specification of coverage, not a refinement proof of
  -- `clauses.ml`.

  module Coverage (ctors : ℕ → List (Σ ℕ (λ _ → List ℕ))) where
    Ctor : Set
    Ctor = Σ ℕ (λ _ → List ℕ)

    data _∈ᶜ_ (x : Ctor) : List Ctor → Set where
      here : ∀ {xs} → x ∈ᶜ (x ∷ xs)
      there : ∀ {y xs} → x ∈ᶜ xs → x ∈ᶜ (y ∷ xs)

    -- Closed values of a type, built from its constructors.
    mutual
      data Typed : Val → ℕ → Set where
        typed : ∀ {T c As args} → (c , As) ∈ᶜ ctors T → AllTyped args As →
          Typed (vcon c args) T

      data AllTyped : List Val → List ℕ → Set where
        [] : AllTyped [] []
        _∷_ : ∀ {v vs T Ts} → Typed v T → AllTyped vs Ts → AllTyped (v ∷ vs) (T ∷ Ts)

    count : ∀ {A : Set} → List A → ℕ
    count [] = 0
    count (_ ∷ xs) = suc (count xs)

    variables : ℕ → List Pat
    variables zero = []
    variables (suc k) = var ∷ variables k

    all-variables : ℕ → List Pat → Bool
    all-variables zero [] = true
    all-variables (suc n) (var ∷ ps) = all-variables n ps
    all-variables _ _ = false

    -- The rows of the branch for constructor c with k arguments.
    specialize : ℕ → ℕ → List (List Pat) → List (List Pat)
    specialize c k [] = []
    specialize c k ([] ∷ rows) = specialize c k rows
    specialize c k ((var ∷ ps) ∷ rows) = (variables k ++ ps) ∷ specialize c k rows
    specialize c k ((pcon d qs ∷ ps) ∷ rows) with (d == c) ∧ (count qs == k)
    ... | true = (qs ++ ps) ∷ specialize c k rows
    ... | false = specialize c k rows

    mutual
      cover : ℕ → List ℕ → List (List Pat) → Bool
      cover zero Ts rows = false
      cover (suc fuel) Ts [] = false
      cover (suc fuel) Ts (row ∷ rows) with all-variables (count Ts) row
      ... | true = true
      ... | false = split fuel Ts (row ∷ rows)

      split : ℕ → List ℕ → List (List Pat) → Bool
      split fuel [] rows = false
      split fuel (T ∷ Ts) rows = branches fuel Ts rows (ctors T)

      branches : ℕ → List ℕ → List (List Pat) → List Ctor → Bool
      branches fuel Ts rows [] = true
      branches fuel Ts rows ((c , As) ∷ cs) =
        cover fuel (As ++ Ts) (specialize c (count As) rows) ∧ branches fuel Ts rows cs

    -- Some row matches the values.
    data Some (vs : List Val) : List (List Pat) → Set where
      now : ∀ {row rows} → matches row vs ≡ true → Some vs (row ∷ rows)
      later : ∀ {row rows} → Some vs rows → Some vs (row ∷ rows)

    ==-sound′ : ∀ m n → (m == n) ≡ true → m ≡ n
    ==-sound′ zero zero p = refl
    ==-sound′ (suc m) (suc n) p = cong suc (==-sound′ m n p)

    suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
    suc-injective refl = refl

    typed-count : ∀ {vs Ts} → AllTyped vs Ts → count vs ≡ count Ts
    typed-count [] = refl
    typed-count (v ∷ vs) = cong suc (typed-count vs)

    typed-++ : ∀ {as bs As Bs} → AllTyped as As → AllTyped bs Bs → AllTyped (as ++ bs) (As ++ Bs)
    typed-++ [] bs = bs
    typed-++ (a ∷ as) bs = a ∷ typed-++ as bs

    matches-++ : ∀ xs ys as bs → count xs ≡ count as →
      matches (xs ++ ys) (as ++ bs) ≡ (matches xs as ∧ matches ys bs)
    matches-++ [] ys [] bs same = refl
    matches-++ (x ∷ xs) ys (a ∷ as) bs same
      rewrite matches-++ xs ys as bs (suc-injective same) =
      sym (∧-assoc (match x a) (matches xs as) (matches ys bs))

    variables-count : ∀ k → count (variables k) ≡ k
    variables-count zero = refl
    variables-count (suc k) = cong suc (variables-count k)

    variables-match : ∀ vs → matches (variables (count vs)) vs ≡ true
    variables-match [] = refl
    variables-match (v ∷ vs) = variables-match vs

    all-variables-match : ∀ n row vs → all-variables n row ≡ true → count vs ≡ n → matches row vs ≡ true
    all-variables-match zero [] [] yes same = refl
    all-variables-match (suc n) (var ∷ ps) (v ∷ vs) yes same =
      all-variables-match n ps vs yes (suc-injective same)
    all-variables-match zero (p ∷ ps) vs () same
    all-variables-match (suc n) [] vs () same
    all-variables-match (suc n) (pcon c qs ∷ ps) vs () same

    -- A matching row of a branch comes from a matching row of the matrix.
    specialize-sound : ∀ c args ws rows →
      Some (args ++ ws) (specialize c (count args) rows) → Some (vcon c args ∷ ws) rows
    specialize-sound c args ws [] ()
    specialize-sound c args ws ([] ∷ rows) found = later (specialize-sound c args ws rows found)
    specialize-sound c args ws ((var ∷ ps) ∷ rows) (now m) =
      now (trans (sym (cong (_∧ matches ps ws) (variables-match args)))
        (trans (sym (matches-++ (variables (count args)) ps args ws (variables-count (count args)))) m))
    specialize-sound c args ws ((var ∷ ps) ∷ rows) (later found) =
      later (specialize-sound c args ws rows found)
    specialize-sound c args ws ((pcon d qs ∷ ps) ∷ rows) found
      with (d == c) ∧ (count qs == count args) in chosen
    specialize-sound c args ws ((pcon d qs ∷ ps) ∷ rows) (now m) | true =
      now (trans (cong (λ b → (b ∧ matches qs args) ∧ matches ps ws)
                   (∧-left {d == c} {count qs == count args} chosen))
            (trans (sym (matches-++ qs ps args ws
                          (==-sound′ (count qs) (count args)
                            (∧-right {d == c} {count qs == count args} chosen))))
              m))
    specialize-sound c args ws ((pcon d qs ∷ ps) ∷ rows) (later found) | true =
      later (specialize-sound c args ws rows found)
    ... | false = later (specialize-sound c args ws rows found)

    branch-at : ∀ fuel Ts rows cs {c As} → branches fuel Ts rows cs ≡ true → (c , As) ∈ᶜ cs →
      cover fuel (As ++ Ts) (specialize c (count As) rows) ≡ true
    branch-at fuel Ts rows ((c , As) ∷ cs) ok here = ∧-left ok
    branch-at fuel Ts rows ((d , Bs) ∷ cs) ok (there member) =
      branch-at fuel Ts rows cs (∧-right {cover fuel (Bs ++ Ts) (specialize d (count Bs) rows)} ok) member

    -- When the checker succeeds, every closed argument list matches a row.
    mutual
      cover-sound : ∀ fuel Ts rows → cover fuel Ts rows ≡ true →
        ∀ vs → AllTyped vs Ts → Some vs rows
      cover-sound zero Ts rows () vs typed-vs
      cover-sound (suc fuel) Ts [] () vs typed-vs
      cover-sound (suc fuel) Ts (row ∷ rows) ok vs typed-vs with all-variables (count Ts) row in every
      ... | true = now (all-variables-match (count Ts) row vs every (typed-count typed-vs))
      ... | false = split-sound fuel Ts (row ∷ rows) ok vs typed-vs

      split-sound : ∀ fuel Ts rows → split fuel Ts rows ≡ true →
        ∀ vs → AllTyped vs Ts → Some vs rows
      split-sound fuel [] rows () vs typed-vs
      split-sound fuel (T ∷ Ts) rows ok (vcon c args ∷ ws) (typed {As = As} member typed-args ∷ typed-ws)
        with cover-sound fuel (As ++ Ts) (specialize c (count As) rows) (branch-at fuel Ts rows (ctors T) ok member)
               (args ++ ws) (typed-++ typed-args typed-ws)
      ... | found rewrite sym (typed-count typed-args) = specialize-sound c args ws rows found

    -- So the first matching clause always exists for typed arguments.
    first-row : List (List Pat) → List Val → Maybe ℕ
    first-row [] vs = nothing
    first-row (row ∷ rows) vs with matches row vs
    ... | true = just zero
    ... | false with first-row rows vs
    ...   | nothing = nothing
    ...   | just k = just (suc k)

    some-first : ∀ vs rows → Some vs rows → Σ ℕ (λ k → first-row rows vs ≡ just k)
    some-first vs (row ∷ rows) (now m) rewrite m = zero , refl
    some-first vs (row ∷ rows) (later found) with matches row vs
    ... | true = zero , refl
    ... | false with first-row rows vs | some-first vs rows found
    ...   | just k | _ = suc k , refl
    ...   | nothing | (_ , ())

    covered-first : ∀ fuel Ts rows → cover fuel Ts rows ≡ true →
      ∀ vs → AllTyped vs Ts → Σ ℕ (λ k → first-row rows vs ≡ just k)
    covered-first fuel Ts rows ok vs typed-vs =
      some-first vs rows (cover-sound fuel Ts rows ok vs typed-vs)

    --------------------------------------------------------------------
    -- Any choice of split column is sound

    -- Agda splits at the leftmost constructor pattern of the first row,
    -- not always at the first column. `Choice pick` lets a strategy choose
    -- the column from the types and rows. The column is moved to the front
    -- of every row, of the values, and of the types (`pull`), and the split
    -- proceeds as before. `cover-at-sound` proves that the checker is sound
    -- for every strategy: the strategy decides only which definitions are
    -- accepted. `leftmost` is the strategy of Agda; the first column is
    -- `pick = 0`, which is `cover` above.
    front : ∀ {A : Set} → A → List A → List A
    front x [] = x ∷ []
    front x (y ∷ ys) = y ∷ x ∷ ys

    -- Move the element at position i to the front; out of range, keep.
    pull : ∀ {A : Set} → ℕ → List A → List A
    pull zero xs = xs
    pull (suc i) [] = []
    pull (suc i) (x ∷ xs) = front x (pull i xs)

    pull-rows : ℕ → List (List Pat) → List (List Pat)
    pull-rows i [] = []
    pull-rows i (row ∷ rows) = pull i row ∷ pull-rows i rows

    count-front : ∀ {A : Set} (x : A) xs → count (front x xs) ≡ suc (count xs)
    count-front x [] = refl
    count-front x (y ∷ ys) = refl

    count-pull : ∀ {A : Set} i (xs : List A) → count (pull i xs) ≡ count xs
    count-pull zero xs = refl
    count-pull (suc i) [] = refl
    count-pull (suc i) (x ∷ xs) =
      trans (count-front x (pull i xs)) (cong suc (count-pull i xs))

    matches-count : ∀ ps vs → matches ps vs ≡ true → count ps ≡ count vs
    matches-count [] [] _ = refl
    matches-count [] (v ∷ vs) ()
    matches-count (p ∷ ps) [] ()
    matches-count (p ∷ ps) (v ∷ vs) m =
      cong suc (matches-count ps vs (∧-right {match p v} m))

    ∧-swap : ∀ a b c → (a ∧ (b ∧ c)) ≡ (b ∧ (a ∧ c))
    ∧-swap true b c = refl
    ∧-swap false true c = refl
    ∧-swap false false c = refl

    matches-front : ∀ p ps v vs → count ps ≡ count vs →
      matches (front p ps) (front v vs) ≡ (match p v ∧ matches ps vs)
    matches-front p [] v [] _ = refl
    matches-front p [] v (w ∷ ws) ()
    matches-front p (q ∷ qs) v [] ()
    matches-front p (q ∷ qs) v (w ∷ ws) _ =
      ∧-swap (match q w) (match p v) (matches qs ws)

    matches-pull : ∀ i ps vs → count ps ≡ count vs →
      matches (pull i ps) (pull i vs) ≡ matches ps vs
    matches-pull zero ps vs _ = refl
    matches-pull (suc i) [] [] _ = refl
    matches-pull (suc i) [] (v ∷ vs) ()
    matches-pull (suc i) (p ∷ ps) [] ()
    matches-pull (suc i) (p ∷ ps) (v ∷ vs) same =
      trans
        (matches-front p (pull i ps) v (pull i vs)
          (trans (count-pull i ps)
            (trans (suc-injective same) (sym (count-pull i vs)))))
        (cong (match p v ∧_) (matches-pull i ps vs (suc-injective same)))

    -- A row that matches the moved values matches the values.
    unpull : ∀ i row vs → matches (pull i row) (pull i vs) ≡ true → matches row vs ≡ true
    unpull i row vs m =
      trans
        (sym (matches-pull i row vs
          (trans (sym (count-pull i row))
            (trans (matches-count (pull i row) (pull i vs) m) (count-pull i vs)))))
        m

    some-unpull : ∀ i vs rows → Some (pull i vs) (pull-rows i rows) → Some vs rows
    some-unpull i vs (row ∷ rows) (now m) = now (unpull i row vs m)
    some-unpull i vs (row ∷ rows) (later found) = later (some-unpull i vs rows found)

    typed-front : ∀ {v vs T Ts} → Typed v T → AllTyped vs Ts →
      AllTyped (front v vs) (front T Ts)
    typed-front v [] = v ∷ []
    typed-front v (w ∷ ws) = w ∷ v ∷ ws

    typed-pull : ∀ i {vs Ts} → AllTyped vs Ts → AllTyped (pull i vs) (pull i Ts)
    typed-pull zero typed-vs = typed-vs
    typed-pull (suc i) [] = []
    typed-pull (suc i) (v ∷ vs) = typed-front v (typed-pull i vs)

    module Choice (pick : List ℕ → List (List Pat) → ℕ) where
      mutual
        cover-at : ℕ → List ℕ → List (List Pat) → Bool
        cover-at zero Ts rows = false
        cover-at (suc fuel) Ts [] = false
        cover-at (suc fuel) Ts (row ∷ rows) with all-variables (count Ts) row
        ... | true = true
        ... | false = split-at fuel (pick Ts (row ∷ rows)) Ts (row ∷ rows)

        split-at : ℕ → ℕ → List ℕ → List (List Pat) → Bool
        split-at fuel i Ts rows = split-front fuel (pull i Ts) (pull-rows i rows)

        split-front : ℕ → List ℕ → List (List Pat) → Bool
        split-front fuel [] rows = false
        split-front fuel (T ∷ Ts) rows = branches-at fuel Ts rows (ctors T)

        branches-at : ℕ → List ℕ → List (List Pat) → List Ctor → Bool
        branches-at fuel Ts rows [] = true
        branches-at fuel Ts rows ((c , As) ∷ cs) =
          cover-at fuel (As ++ Ts) (specialize c (count As) rows) ∧
          branches-at fuel Ts rows cs

      branch-at′ : ∀ fuel Ts rows cs {c As} → branches-at fuel Ts rows cs ≡ true →
        (c , As) ∈ᶜ cs → cover-at fuel (As ++ Ts) (specialize c (count As) rows) ≡ true
      branch-at′ fuel Ts rows ((c , As) ∷ cs) ok here = ∧-left ok
      branch-at′ fuel Ts rows ((d , Bs) ∷ cs) ok (there member) =
        branch-at′ fuel Ts rows cs
          (∧-right {cover-at fuel (Bs ++ Ts) (specialize d (count Bs) rows)} ok) member

      -- Whatever column the strategy picks, an accepted definition leaves
      -- no closed argument list unmatched.
      mutual
        cover-at-sound : ∀ fuel Ts rows → cover-at fuel Ts rows ≡ true →
          ∀ vs → AllTyped vs Ts → Some vs rows
        cover-at-sound zero Ts rows () vs typed-vs
        cover-at-sound (suc fuel) Ts [] () vs typed-vs
        cover-at-sound (suc fuel) Ts (row ∷ rows) ok vs typed-vs
          with all-variables (count Ts) row in every
        ... | true = now (all-variables-match (count Ts) row vs every (typed-count typed-vs))
        ... | false =
          some-unpull (pick Ts (row ∷ rows)) vs (row ∷ rows)
            (split-front-sound fuel (pull (pick Ts (row ∷ rows)) Ts)
              (pull-rows (pick Ts (row ∷ rows)) (row ∷ rows)) ok
              (pull (pick Ts (row ∷ rows)) vs)
              (typed-pull (pick Ts (row ∷ rows)) typed-vs))

        split-front-sound : ∀ fuel Ts rows → split-front fuel Ts rows ≡ true →
          ∀ vs → AllTyped vs Ts → Some vs rows
        split-front-sound fuel [] rows () vs typed-vs
        split-front-sound fuel (T ∷ Ts) rows ok (vcon c args ∷ ws)
          (typed {As = As} member typed-args ∷ typed-ws)
          with cover-at-sound fuel (As ++ Ts) (specialize c (count As) rows)
                 (branch-at′ fuel Ts rows (ctors T) ok member)
                 (args ++ ws) (typed-++ typed-args typed-ws)
        ... | found rewrite sym (typed-count typed-args) =
          specialize-sound c args ws rows found

    -- Agda's strategy: the leftmost constructor pattern of the first row.
    leftmost-pattern : List Pat → ℕ
    leftmost-pattern [] = zero
    leftmost-pattern (var ∷ ps) = suc (leftmost-pattern ps)
    leftmost-pattern (pcon _ _ ∷ ps) = zero

    leftmost : List ℕ → List (List Pat) → ℕ
    leftmost Ts [] = zero
    leftmost Ts (row ∷ rows) = leftmost-pattern row

    open Choice leftmost public using ()
      renaming (cover-at to cover-leftmost; cover-at-sound to cover-leftmost-sound)

  -- Bool is type 0 with constructors 0 and 1. The leftmost strategy
  -- accepts `swap-and` below, which matches on its second argument first,
  -- and rejects a definition that misses a case.
  module ColumnExamples where
    bool : ℕ → List (Σ ℕ (λ _ → List ℕ))
    bool zero = (0 , []) ∷ (1 , []) ∷ []
    bool (suc _) = []

    open Coverage bool using (cover-leftmost)

    -- swap-and x true = x; swap-and x false = false
    swap-and : List (List Pat)
    swap-and = (var ∷ pcon 0 [] ∷ []) ∷ (var ∷ pcon 1 [] ∷ []) ∷ []

    _ : cover-leftmost 4 (0 ∷ 0 ∷ []) swap-and ≡ true
    _ = refl

    -- Only true true.
    partial : List (List Pat)
    partial = (pcon 0 [] ∷ pcon 0 [] ∷ []) ∷ []

    _ : cover-leftmost 4 (0 ∷ 0 ∷ []) partial ≡ false
    _ = refl
