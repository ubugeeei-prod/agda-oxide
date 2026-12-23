let accepts, rejects = Source_cases.(accepts, rejects)

let sized, naturals, postulated =
  Sizes_sources_test.(sized, naturals, postulated)

let register it =
  it "should take the maximum with ∞ as ∞ and drop a smaller size" (fun () ->
      accepts ~options:sized
        "open import Agda.Builtin.Size\n\
         m1 : (i : Size) → Size< (↑ (i ⊔ˢ ∞))\n\
         m1 i = i\n\
         m2 : (i : Size) → Size< (↑ (∞ ⊔ˢ i))\n\
         m2 i = ∞\n\
         m3 : (i j : Size) → Size< (↑ ((↑ i) ⊔ˢ i))\n\
         m3 i j = i\n\
         m4 : (i j : Size) → Size< (↑ (i ⊔ˢ (↑ i)))\n\
         m4 i j = ↑ i\n\
         m5 : (i j : Size) → Size< (↑ ((i ⊔ˢ j) ⊔ˢ ∞))\n\
         m5 i j = j\n\
         m6 : (i j : Size) → Size< (↑ (∞ ⊔ˢ (i ⊔ˢ j)))\n\
         m6 i j = j\n";
      accepts ~options:sized
        (naturals
       ^ "k : (i : Size) → (j : Size< i) → SNat j → SNat ∞\n\
          k i j n = suc (suc n)\n\
          mx : (i j : Size) → SNat i → SNat (i ⊔ˢ j)\n\
          mx i j n = n\n\
          mx2 : (i j : Size) → SNat i → SNat j → SNat (↑ (i ⊔ˢ j))\n\
          mx2 i j n m = suc m\n"));
  it "should compare sizes by their maximum views, as Agda does" (fun () ->
      accepts ~options:sized (postulated ^ "g : P (↑ ∞) → P ∞\ng p = p\n");
      accepts ~options:sized
        (postulated
       ^ "g : (i j : Size) → P (i ⊔ˢ j) → P (j ⊔ˢ i)\ng i j p = p\n");
      rejects ~options:sized
        (postulated ^ "g : (i : Size) → P i → P ∞\ng i p = p\n")
        "!=<";
      rejects ~options:sized
        (postulated ^ "g : (i : Size) → P ∞ → P i\ng i p = p\n")
        "!=<";
      rejects ~options:sized
        (postulated ^ "g : (i : Size) → P ∞ → P (f i)\ng i p = p\n")
        "!=<";
      accepts ~options:sized
        (postulated ^ "g : (i : Size) → P (i ⊔ˢ (↑ i)) → P (↑ i)\ng i p = p\n");
      accepts ~options:sized
        (postulated ^ "g : (i : Size) → P (i ⊔ˢ ∞) → P ∞\ng i p = p\n");
      accepts ~options:sized
        (naturals ^ "g : (i j : Size) → SNat i → SNat (i ⊔ˢ j)\ng i j n = n\n");
      accepts ~options:sized
        (naturals
       ^ "g : (i j : Size) → SNat ((↑ i) ⊔ˢ i) → SNat (↑ i)\ng i j n = n\n");
      (* A view drops the smaller view of the same variable wherever it
         stands among others. Pinned Agda 2.8.0 accepts these and rejects
         the two below them with unsolved size constraints. *)
      List.iter
        (fun (left, right) ->
          accepts ~options:sized
            (postulated ^ "g : (i j k : Size) → P (" ^ left ^ ") → P (" ^ right
           ^ ")\ng i j k p = p\n"))
        [
          ("(i ⊔ˢ j) ⊔ˢ (↑ i)", "j ⊔ˢ (↑ i)");
          ("((↑ i) ⊔ˢ j) ⊔ˢ i", "(↑ i) ⊔ˢ j");
          ("i ⊔ˢ (j ⊔ˢ (↑ i))", "j ⊔ˢ (↑ i)");
        ];
      accepts ~options:sized
        (naturals
       ^ "g : (i j k : Size) → SNat ((i ⊔ˢ k) ⊔ˢ j) →\n\
         \  SNat ((j ⊔ˢ (↑ i)) ⊔ˢ k)\n\
          g i j k n = n\n");
      rejects ~options:sized
        (postulated
       ^ "g : (i j : Size) → P ((↑ i) ⊔ˢ j) → P (i ⊔ˢ j)\ng i j p = p\n")
        "Cannot solve size constraints: ↑ i =< i ⊔ˢ j";
      rejects ~options:sized
        (naturals
       ^ "g : (i j : Size) → SNat ((↑ i) ⊔ˢ j) → SNat (i ⊔ˢ j)\ng i j n = n\n")
        "Cannot solve size constraints: ↑ i =< i ⊔ˢ j");
  it "should compare successors of infinity under a neutral application"
    (fun () ->
      let source = {|
open import Agda.Builtin.Size
postulate f : Size → ℕ
|} in
      accepts ~options:sized
        (source
       ^ {|
left : f (↑ ∞) ≡ f ∞
left = refl
right : f ∞ ≡ f (↑ (↑ ∞))
right = refl
|}
        );
      rejects ~options:sized
        (source ^ {|
bad : (i : Size) → f (↑ i) ≡ f ∞
bad i = refl
|})
        "!=<")
