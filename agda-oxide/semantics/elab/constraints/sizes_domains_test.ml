let accepts, rejects = Source_cases.(accepts, rejects)
let sized, naturals = Sizes_sources_test.(sized, naturals)

let register it =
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
  it "should require a bounded size lambda domain to be inhabited" (fun () ->
      let preamble =
        "open import Agda.Builtin.Size\npostulate f : Size → Size\n"
      in
      List.iter
        (fun bound ->
          rejects ~options:sized
            (preamble ^ "bad : (i : Size) → Size< (" ^ bound ^ ") → Size\n"
           ^ "bad i = λ j → j\n")
            "Possibly empty type of sizes")
        [ "i"; "f i"; "i ⊔ˢ ∞" ];
      accepts ~options:sized
        (preamble
       ^ {|successor : (i : Size) → Size< (↑ (f i)) → Size
successor i = λ j → j
infinite : Size< ∞ → Size
infinite = λ j → j
clause : (i : Size) → Size< i → Size
clause i j = j
extended : (i : Size) → Size< i → Size
extended i = λ where j → j
omitted : (i : Size) → {j : Size< i} → Size
omitted i = ∞
|}
        ));
  it "should account for transitive size bounds and successor offsets"
    (fun () ->
      let body tail =
        "open import Agda.Builtin.Size\n"
        ^ "test : (i : Size) (j : Size< (↑ ↑ i)) (k : Size< j) " ^ tail ^ "\n"
      in
      rejects ~options:sized
        (body "→ Size< i → Size\ntest i j k = λ m → m")
        "Possibly empty type of sizes: Size< i";
      accepts ~options:sized
        (body "(l : Size< k) → Size< i → Size\ntest i j k l = λ m → m"));
  it "should recheck a lambda domain after later operands solve its bound"
    (fun () ->
      let preamble =
        {|open import Agda.Builtin.Size
postulate
  W : Size → Set
  choose : {i : Size} → (Size< i → Size) → W i → Set
|}
      in
      accepts ~options:sized
        (preamble ^ "good : W ∞ → Set\ngood w = choose (λ j → j) w\n");
      rejects ~options:sized
        (preamble
       ^ "bad : (i : Size) → W i → Set\nbad i w = choose (λ j → j) w\n")
        "Possibly empty type of sizes: Size< i");
  it "should wait for a definition that determines a lambda domain" (fun () ->
      accepts ~options:sized
        {|open import Agda.Builtin.Size
open import Agda.Builtin.Bool
open import Agda.Builtin.Unit

F : Bool → Set
g : F true → F true
g = λ x → x
F true = ⊤
F false = ⊤
|})
