let accepts, rejects = Source_cases.(accepts, rejects)
let sized, thunks, invariant = Sizes_sources_test.(sized, thunks, invariant)

let register it =
  it "should find the polarity of a size through every kind of field" (fun () ->
      (* Projections, sorts, and redexes that do not mention the size. *)
      accepts ~options:sized
        "open import Agda.Builtin.Size\n\
         record R (i : Size) : Set₁ where\n\
        \  field T : Set\n\
         data D (i : Size) : Set₁ where\n\
        \  c : R.T (record { T = ℕ }) → Set → D i\n\
         up : ∀ {i} → D i → D (↑ i)\n\
         up x = x\n\
         data E (i : Size) : Set₁ where\n\
        \  e : ((λ (X : Set) → X) ℕ) → E i\n\
         upE : ∀ {i} → E i → E (↑ i)\n\
         upE x = x\n";
      (* A bound of a function domain occurs contravariantly. *)
      rejects ~options:sized
        "open import Agda.Builtin.Size\n\
         data D (i : Size) : Set where\n\
        \  c : (Size< i → ℕ) → D i\n\
         up : ∀ {i} → D i → D (↑ i)\n\
         up x = x\n"
        "!=<";
      accepts ~options:sized
        "open import Agda.Builtin.Size\n\
         data D (i : Size) : Set where\n\
        \  c : ((j : Size< i) → Size< j → ℕ) → D i\n\
         dn : ∀ {i} → D (↑ i) → D i\n\
         dn x = x\n");
  let sized_data fields = "open import Agda.Builtin.Size\n" ^ fields in
  let up = "up : ∀ {i} → D i → D (↑ i)\nup x = x\n" in
  let down = "dn : ∀ {i} → D (↑ i) → D i\ndn x = x\n" in
  it "should meet the polarities of a size in several fields" (fun () ->
      accepts ~options:sized
        (sized_data
           "data D (i : Size) : Set where\n  c : Size< i → Size< i → D i\n"
        ^ up);
      accepts ~options:sized
        (sized_data
           "data D (i : Size) : Set where\n\
           \  c : (Size< i → ℕ) → (Size< i → ℕ) → D i\n"
        ^ down);
      (* Covariant and contravariant fields make the size invariant. *)
      let mixed =
        sized_data
          "data D (i : Size) : Set where\n  c : Size< i → (Size< i → ℕ) → D i\n"
      in
      rejects ~options:sized (mixed ^ up) "!=<";
      rejects ~options:sized (mixed ^ down) "!=<";
      (* An argument of a postulate is invariant. *)
      rejects ~options:sized
        (sized_data
           "postulate F : Size → Set\n\
            data D (i : Size) : Set where\n\
           \  c : Size< i → F i → D i\n"
        ^ up)
        "!=<");
  it "should compose the polarities of nested positions" (fun () ->
      (* The domain of a contravariant type is covariant. *)
      accepts ~options:sized
        (sized_data
           "data C (i : Size) : Set where\n\
           \  c : (Size< i → ℕ) → C i\n\
            data D (i : Size) : Set where\n\
           \  e : (C i → ℕ) → D i\n"
        ^ up);
      (* So is the domain of a domain. *)
      accepts ~options:sized
        (sized_data
           "data D (i : Size) : Set where\n  c : ((Size< i → ℕ) → ℕ) → D i\n"
        ^ up);
      (* The maximum of sizes is covariant in both. *)
      accepts ~options:sized
        (sized_data
           "data D (i : Size) : Set where\n  c : Size< (i ⊔ˢ i) → D i\n"
        ^ up));
  it "should ignore solved level arguments when computing size polarity"
    (fun () ->
      let source =
        {|
open import Agda.Builtin.Size
open import Agda.Primitive
private variable
  a : Level
  A : Set a
  i : Size
mutual
  data D (A : Set a) (i : Size) : Set a where
    nil : D A i
    step : A → Delay A i → D A i
  record Delay (A : Set a) (i : Size) : Set a where
    coinductive
    field force : {j : Size< i} → D A j
open Delay
|}
      in
      accepts ~options:sized
        (source
       ^ {|
cons : A → D A i → D A i
cons x xs = step x λ { .force → xs }
|});
      rejects ~options:sized
        (source ^ {|
bad : ∀ {j : Size< i} → D A j → D A i
bad xs = xs
|})
        "!=<");
  it "should compute both polarities of an inferred size parameter" (fun () ->
      let coerce fields direction =
        thunks ^ "data D (A : Set) i : Set where\n  step : " ^ fields
        ^ " → D A i\ncoerce : ∀ {A} (i : Size) (j : Size< i) → " ^ direction
        ^ "\ncoerce i j p = p\n"
      in
      let down = "D A i → D A j" and up = "D A j → D A i" in
      let delayed = coerce "A → Thunk (D A) i" in
      accepts ~options:sized (delayed down);
      rejects ~options:sized (delayed up) "!=<";
      let bounded = coerce "Size< i" in
      accepts ~options:sized (bounded up);
      rejects ~options:sized (bounded down) "!=<";
      let mixed = coerce "Size< i → Thunk (D A) i" in
      rejects ~options:sized (mixed down) "!=<";
      rejects ~options:sized (mixed up) "!=<");
  it "should preserve dependencies on an inferred size parameter" (fun () ->
      rejects ~options:sized
        {|open import Agda.Builtin.Size
data D i (k : Size< i) : Set where
  step : Size< k → D i k
coerce : (i : Size) (k : Size< i) → D i k → D ∞ k
coerce i k p = p
|}
        "!=<");
  it "should follow positive type parameters inside sized constructor fields"
    (fun () ->
      let family field =
        "open import Agda.Builtin.Size\n\
         open import Agda.Builtin.Sigma\n\
         data D : Size → Set where\n\
        \  c : ∀ {i} → Σ Bool (λ _ → " ^ field
        ^ ") → D (↑ i)\nup : ∀ {i} → D i → D (↑ i)\nup d = d\n"
      in
      accepts ~options:sized (family "Bool → D i");
      rejects ~options:sized (family "Size< i → Bool") "!=<")
