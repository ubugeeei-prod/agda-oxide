let accepts, rejects = Source_cases.(accepts, rejects)

let sized, naturals, streams, postulated, thunks, invariant =
  Sizes_sources_test.(sized, naturals, streams, postulated, thunks, invariant)

let register it =
  it "should compare projected sizes by conversion" (fun () ->
      let source =
        {|
open import Agda.Builtin.Size
record Box : Set where
  field size : Size
open Box
record Stream (i : Size) : Set where
  coinductive
  field
    force : {j : Size< i} → Stream j
open Stream
|}
      in
      accepts ~options:sized
        (source
       ^ {|
project : (b : Box) → Stream (size b) → Stream (size b)
project b x = x
|}
        );
      rejects ~options:sized
        (source
       ^ {|
project : (b c : Box) → Stream (size b) → Stream (size c)
project b c x = x
|}
        )
        "Cannot solve size constraints");
  it "should compare sized types under a strictly positive parameter" (fun () ->
      let source =
        {|
open import Agda.Builtin.Size
data D (i : Size) : Set where
  z : D i
  step : {j : Size< i} → D j → D i
data S (A B : Set) : Set where
  l : A → S A B
  r : B → S A B
|}
      in
      accepts ~options:sized
        (source
       ^ {|
lift : ∀ {i} {j : Size< i} → S (D i) (D j) → S (D i) (D i)
lift x = x
|}
        );
      rejects ~options:sized
        (source
       ^ {|
back : ∀ {i} {j : Size< i} → S (D i) (D i) → S (D i) (D j)
back x = x
|}
        )
        "!=<";
      rejects ~options:sized
        (source
       ^ {|
data C (A : Set) : Set where
  sink : (A → D ∞) → C A
bad : ∀ {i} {j : Size< i} → C (D j) → C (D i)
bad x = x
|}
        )
        "!=<");
  it "should determine a sum eliminator's motive before comparing branch sizes"
    (fun () ->
      accepts ~options:sized
        {|
open import Agda.Builtin.Size
data D (i : Size) : Set where
  z : D i
  step : {j : Size< i} → D j → D i
data S (A B : Set) : Set where
  l : A → S A B
  r : B → S A B
postulate
  combine : ∀ {A B : Set} {C : S A B → Set} →
            ((x : A) → C (l x)) → ((x : B) → C (r x)) → (x : S A B) → C x
  comp : ∀ {A B C : Set} → (B → C) → (A → B) → A → C
  use : ∀ {A B : Set} → A → (A → B) → B
f : ∀ {i} → D i → S (D i) (D i)
f z = r z
f (step p) = use (f p) (combine (comp r step) r)
|});
  it "should distinguish size parameters from sized indices" (fun () ->
      accepts ~options:sized
        (naturals
       ^ "data D (i : Size) : Set where\n\
         \  c : D i\n\
          h : (i j : Size) → D i → D j\n\
          h i j d = d\n");
      accepts ~options:sized
        (naturals
       ^ "data D (i : Size) (k : Size< i) : Set where\n\
         \  c : D i k\n\
          h : (i : Size) (k : Size< i) → D i k → D ∞ k\n\
          h i k d = d\n");
      rejects ~options:sized
        (naturals
       ^ "data D : Size → Set where\n\
         \  c : (i : Size) → (Size< i → SNat ∞) → D (↑ i)\n\
          h : (i : Size) → D i → D ∞\n\
          h i d = d\n")
        "!=<";
      rejects ~options:sized
        (naturals
       ^ "data D : Size → Set where\n\
         \  c : (i : Size) → SNat i → D (i ⊔ˢ i)\n\
          h : (i : Size) → D i → D ∞\n\
          h i d = d\n")
        "!=<";
      (* A type met again in its own mutual block counts as invariant: a
         deliberate deviation that rejects what Agda accepts. *)
      rejects ~options:sized
        (naturals
       ^ "data A (i : Size) : Set\n\
          data B (i : Size) : Set\n\
          data A i where\n\
         \  a : B i → A i\n\
         \  a0 : A i\n\
          data B i where\n\
         \  b : A i → B i\n\
          h : (i : Size) → A i → A ∞\n\
          h i x = x\n")
        "!=<";
      accepts ~options:sized
        (naturals
       ^ "data D (i : Size) : Set where\n\
         \  c : (SNat i → SNat ∞) → D i\n\
          h : (i : Size) → D ∞ → D i\n\
          h i d = d\n");
      rejects ~options:sized
        (naturals
       ^ "data D (F : Size → Set) (i : Size) : Set where\n\
         \  c : F i → D F i\n\
          h : (i : Size) → D SNat i → D SNat ∞\n\
          h i d = d\n")
        "!=<");
  it "should ensure that thunks of sizes are productive" (fun () ->
      accepts ~options:sized
        (thunks
       ^ "_⊕_ : {i : Size} → Conat i → Conat i → Conat i\n\
          zero ⊕ n = n\n\
          suc m ⊕ n = suc λ where .force → m .force ⊕ n\n");
      rejects ~options:sized
        (thunks
       ^ "bad : {i : Size} → Conat i\n\
          bad {i} = suc λ where .force {j} → bad {i}\n")
        "termination checking failed";
      accepts ~options:sized
        (thunks
       ^ "data Fin : Conat ∞ → Set where\n\
         \  zero : Fin zero\n\
         \  suc : ∀ {n} → Fin (n .force) → Fin (suc n)\n");
      accepts ~options:sized
        (streams
       ^ "map : {i : Size} {A B : Set} → (A → B) → Stream i A → Stream i B\n\
          hd (map f s) = f (hd s)\n\
          tl (map f s) = map f (tl s)\n");
      accepts ~options:sized
        (streams
       ^ "repeat : {i : Size} {A : Set} → A → Stream i A\n\
          hd (repeat a) = a\n\
          tl (repeat {i} a) {j} = repeat {j} a\n"));
  it "should ensure that a larger size is no decrease" (fun () ->
      rejects ~options:sized
        (naturals ^ "g : (i : Size) → SNat i → SNat ∞\ng i n = g (↑ i) n\n")
        "termination checking failed";
      accepts ~options:sized
        (naturals
       ^ "g : (i : Size) → SNat i → SNat ∞\n\
          g .(↑ i) (zero {i}) = zero\n\
          g .(↑ ↑ i) (suc {.(↑ i)} (suc {i} n)) = g (↑ i) (suc n)\n\
          g .(↑ ↑ i) (suc {.(↑ i)} (zero {i})) = zero\n"));
  it "should ensure that open sizes and sorts are settled" (fun () ->
      accepts ~options:sized
        (naturals ^ "g : SNat ∞\ng = h where\n  h : SNat ∞\n  h = zero\n");
      rejects ~options:sized
        (naturals
       ^ "g : (i : Size) (j k : Size< i) → SNat j → SNat k → SNat i\n\
          g i j k m n = suc′ m n where\n\
         \  suc′ : {l : Size} → SNat l → SNat l → SNat (↑ l)\n\
         \  suc′ a b = suc a\n")
        "Cannot solve size constraints";
      accepts ~options:sized
        (naturals
       ^ "All : (Size → Set) → Set\n\
          All F = ∀ {i} → F i\n\
          x : All SNat → SNat ∞\n\
          x a = a\n");
      accepts ~options:sized (naturals ^ "T : Set → SizeUniv\nT A = Size\n"));
  it "should ensure that a size the solver does not understand waits" (fun () ->
      rejects ~options:sized
        (postulated
       ^ "postulate Q : Size → Set\ng : (i : Size) → P i → Q i\ng i p = p\n")
        "!=<";
      (* [↑ i ≤ f i] and [↑ j ≤ f i] stay unsolved, as in Agda. *)
      rejects ~options:sized
        (postulated ^ "g : (i : Size) → Size< (f i)\ng i = i\n")
        "Cannot solve size constraints";
      rejects ~options:sized
        (postulated ^ naturals
       ^ "h : (i : Size) (j : Size< (f i)) → SNat j → SNat (f i)\n\
          h i j n = suc n\n")
        "Cannot solve size constraints");
  it "should find a domain below ∞ or a successor inhabited" (fun () ->
      accepts ~options:sized
        (naturals
       ^ "apply∞ : (Size< ∞ → SNat ∞) → SNat ∞\n\
          apply∞ f = f ∞\n\
          c1 : SNat ∞\n\
          c1 = apply∞ (λ j → zero)\n\
          applyS : (i : Size) → (Size< (↑ i) → SNat ∞) → SNat ∞\n\
          applyS i f = f i\n\
          c2 : Size → SNat ∞\n\
          c2 i = applyS i (λ j → zero)\n"));
  it "should report a size metavariable without an upper bound" (fun () ->
      rejects ~options:sized
        (naturals
       ^ "pred : ∀ {i} → SNat (↑ i) → SNat i\n\
          pred zero = zero\n\
          pred (suc n) = n\n")
        "inconsistent upper bound");
  it "should reject a size constraint that a later solution contradicts"
    (fun () ->
      (* [j] is solved to [i] after [↑ j ≤ i] waits, as Agda also rejects. *)
      rejects ~options:sized
        (naturals
       ^ "postulate P : Size → Set\n\
          g : {j : Size} → SNat (↑ j) → P j → SNat (↑ j)\n\
          g n p = n\n\
          bad : (i : Size) → P i → SNat i → SNat i\n\
          bad i p n = g (suc n) p\n")
        "↑ i";
      accepts ~options:sized
        (naturals
       ^ "f : (i : Size) → SNat i → SNat ∞\n\
          f i n = suc {_} n\n\
          k : (i : Size) → (j : Size) → SNat j → SNat ∞\n\
          k i j n = f _ n\n"))
