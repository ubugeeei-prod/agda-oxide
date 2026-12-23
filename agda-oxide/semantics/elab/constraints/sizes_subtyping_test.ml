let accepts, rejects = Source_cases.(accepts, rejects)
let sized, naturals = Sizes_sources_test.(sized, naturals)

let register it =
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
  it "should ensure that function domains are contravariant" (fun () ->
      accepts ~options:sized
        (naturals
       ^ "g : (i : Size) → (SNat ∞ → SNat ∞) → SNat i → SNat ∞\ng i h = h\n");
      rejects ~options:sized
        (naturals
       ^ "g : (i : Size) → (SNat i → SNat ∞) → SNat ∞ → SNat ∞\ng i h = h\n")
        "!=<");
  it "should ensure that size subtyping only goes up" (fun () ->
      accepts ~options:sized
        (naturals
       ^ "grow : {i : Size} → SNat i → SNat (↑ i)\n\
          grow n = n\n\
          forget : {i : Size} → SNat i → SNat ∞\n\
          forget n = n\n");
      rejects ~options:sized
        (naturals ^ "shrink : {i : Size} → SNat (↑ i) → SNat i\nshrink n = n\n")
        "!=<";
      (* A bounded size is below its bound, and a size coerces to a
         bounded size type by its value. *)
      accepts ~options:sized
        (naturals
       ^ "f : (i : Size) (j : Size< i) → SNat j → SNat i\n\
          f i j n = n\n\
          h : (i : Size) → Size< (↑ i)\n\
          h i = i\n");
      rejects ~options:sized
        (naturals ^ "below : (i : Size) → Size< i\nbelow i = i\n")
        "!=<")
