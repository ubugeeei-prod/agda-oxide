let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  let options = "{-# OPTIONS --erasure #-}\n" in
  it "should erase aliases without erasing the original module" (fun () ->
      let declarations =
        {|
module M where
  x = 1
module @0 N = M
module P (n : ℕ) where
  y = n
module @erased Q (@0 n : ℕ) = P n
|}
      in
      accepts ~options (declarations ^ "a : ℕ\na = M.x\n@0 b : ℕ\nb = Q.y 1\n");
      List.iter
        (fun rhs ->
          rejects ~options
            (declarations ^ "a : ℕ\na = " ^ rhs ^ "\n")
            "[DefinitionIsErased]")
        [ "N.x"; "Q.y 1" ]);
  it "should check erasure through argumentless module aliases" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let declarations =
        {|module Original where
  value : ℕ
  value = 7
  data D : Set where
    c : D
  record R : Set where
    field result : ℕ
  pattern patternZero = zero
@0 T : Set
T = ℕ
  module T where
    module Alias = Original
|}
      in
      accepts ~options
        (declarations
       ^ {|ordinary : ℕ
ordinary = Original.value
ordinaryConstructor : Original.D
ordinaryConstructor = Original.c
@0 erased : ℕ
erased = T.Alias.value
@0 erasedConstructor : Original.D
erasedConstructor = T.Alias.c
fromPattern : Original.D → ℕ
fromPattern T.Alias.c = 0
fromSynonym : ℕ
fromSynonym = T.Alias.patternZero
|}
        );
      List.iter
        (fun (source, name) ->
          rejects ~options (declarations ^ source)
            ("[DefinitionIsErased] Identifier " ^ name))
        [
          ("bad : ℕ\nbad = T.Alias.value\n", "T.Alias.value");
          ("bad : Original.D\nbad = T.Alias.c\n", "T.Alias.c");
          ( "bad : Original.R → ℕ\nbad r = r .T.Alias.R.result\n",
            "T.Alias.R.result" );
          ("open T.Alias using (value)\nbad : ℕ\nbad = value\n", "value");
          ( "module Again = T.Alias renaming (value to code)\n\
             bad : ℕ\n\
             bad = Again.code\n",
            "Again.code" );
        ]);
  it "should keep syntax erased through a second module alias" (fun () ->
      let declarations =
        {|
module M where
  suc′ : ℕ → ℕ
  suc′ x = suc x
  syntax suc′ m = ⟪ m ⟫
module @0 N = M
module P = N
|}
      in
      let use = "test : ℕ\ntest = P.⟪ 3 ⟫\n" in
      accepts ~options (declarations ^ "@0 " ^ use);
      rejects ~options (declarations ^ use) "[DefinitionIsErased]");
  it "should keep an erased alias erased after either kind of application"
    (fun () ->
      let declarations =
        {|
module M (n : ℕ) where
  f : ℕ
  f = n
module @0 Hidden = M
module Applied = Hidden 2
module Inst = Hidden {{...}}
instance
  two : ℕ
  two = 2
|}
      in
      accepts ~options
        (declarations ^ "@0 test : ℕ\ntest = Applied.f + Inst.f\n");
      List.iter
        (fun name ->
          rejects ~options
            (declarations ^ "test : ℕ\ntest = " ^ name ^ "\n")
            "[DefinitionIsErased]")
        [ "Applied.f"; "Inst.f" ]);
  it "should reject copying an abstract record whose constructor is hidden"
    (fun () ->
      (* Pinned Agda 2.8.0 reports NotInScope for the constructor at each
         rejected application below and checks each accepted one. *)
      let inner named =
        "module Inner (A : Set₁) where\n\
        \  abstract\n\
        \    record Pair : Set₁ where\n"
        ^ (if named then "      constructor pair\n" else "")
        ^ "      field\n        fst : A\n"
      in
      let hidden = "the constructor of an abstract record" in
      rejects
        (inner false ^ "module M = Inner Set\n")
        ("Inner.Pair.constructor, " ^ hidden);
      rejects (inner true ^ "open Inner Set\n") ("Inner.pair, " ^ hidden);
      (* An alias copies too, and so does a re-export. *)
      rejects
        (inner false ^ "module Outer where\n  open Inner Set public\n"
       ^ "module M = Outer\n")
        hidden;
      (* A named constructor is reachable from abstract definitions in the
         module around its record's; [Pair.constructor] only within it. *)
      let in_abstract named =
        inner named
        ^ "abstract\n\
          \  f : Set₁\n\
          \  f = Set\n\
          \    where\n\
          \      module M = Inner Set\n"
      in
      accepts (in_abstract true);
      rejects (in_abstract false) hidden;
      (* Abstract data hides its constructors from the copy, and a filtered
         application or the record's own module copies no constructor. *)
      accepts
        "module Inner where\n\
        \  abstract\n\
        \    data Box : Set₁ where\n\
        \      box : Set → Box\n\
         module M = Inner\n";
      accepts
        (inner false
       ^ "  x : Set₁\n\
         \  x = A\n\
          module M = Inner Set using (x)\n\
          module N = Inner.Pair\n");
      let library =
        ( "Sealed",
          "module Sealed where\n\
           abstract\n\
          \  record Pair : Set₁ where\n\
          \    constructor pair\n\
          \    field\n\
          \      fst : Set\n" )
      in
      rejects ~modules:[ library ] "import Sealed\nmodule M = Sealed\n"
        ("Sealed.pair, " ^ hidden))
