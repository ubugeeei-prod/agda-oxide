let register it =
  it "should check every distinct branch of a shared erasure solution"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let rec shared = function
        | 0 -> "Base"
        | n -> "twice (" ^ shared (n - 1) ^ ")"
      in
      let source body depth last =
        {|postulate
  @0 hidden : Set
  Base : Set
  Pair : Set → Set → Set
  P : Set → Set
  infer : {X : Set} → P X

twice : Set → Set
twice X = |}
        ^ body ^ {|

test : P (Pair (|} ^ shared depth ^ ") " ^ last
        ^ ")\ntest = infer\n"
      in
      let check source =
        Source_cases.accepts ~bare:true ~options (source "Base");
        Source_cases.rejects ~bare:true ~options (source "hidden")
          "Cannot solve erasure constraint"
      in
      check (source "Pair X X" 11);
      check (source "Pair (Base → X) (Base → X)" 13));
  it "should distinguish alternating pairs after a long erasure walk" (fun () ->
      let options = "{-# OPTIONS --erasure --without-K #-}\n" in
      let rec grow = function
        | 0 -> "Pair"
        | n -> "grow (" ^ grow (n - 1) ^ ")"
      in
      let source last =
        {|
postulate
  @0 hidden : Set
  Base Other : Set
  Pair : Set → Set → Set
  P : Set → Set
  infer : {X : Set} → P X

grow : (Set → Set → Set) → Set → Set → Set
grow f X Y = f (Pair X Y) (Pair Y X)

test : P (Pair (|}
        ^ grow 20 ^ " Base Other) " ^ last ^ ")\ntest = infer\n"
      in
      Source_cases.accepts ~bare:true ~options (source "Base");
      Source_cases.rejects ~bare:true ~options (source "hidden")
        "Cannot solve erasure constraint")
