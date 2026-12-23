let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should distinguish registered sort and function keys before conversion"
    (fun () ->
      let source instances result =
        {|data Bit : Set where yes no : Bit
data D : Set₁ where
record C .(A : Set₁) : Set where
  field tag : Bit
read : (A : Set₁) ⦃ c : C A ⦄ → Bit
read A ⦃ c ⦄ = C.tag c
|}
        ^ instances ^ "\n" ^ result ^ "\n"
      in
      let register index =
        "instance\n  univ : C " ^ index ^ "\n  univ .C.tag = yes\n"
      in
      let read index = "answer : Bit\nanswer = read " ^ index in
      let arrow = "(Set → Set)" and hidden = "({T : Set} → Set)" in
      let accept instances result =
        accepts ~bare:true (source instances result)
      in
      let reject instance result =
        rejects ~bare:true
          (source (register instance) result)
          "No instance of type C"
      in
      accept (register "Set") (read "Set");
      accept (register hidden) (read hidden);
      accept (register "Set") (read arrow ^ " ⦃ univ ⦄");
      accept "" "answer : ⦃ c : C Set ⦄ → Bit\nanswer = read (Set → Set)";
      reject "Set" (read arrow);
      reject arrow (read "Set");
      reject hidden (read arrow);
      reject "D" (read arrow);
      reject "Set" "answer : (T : Set₁) → Bit\nanswer T = read T";
      reject "Set" "answer : (F : Set → Set₁) → Bit\nanswer F = read (F Bit)";
      reject "Set"
        {|record Box : Set₂ where
  field dom : Set₁
answer : (b : Box) → Bit
answer b = read (Box.dom b)|});
  it "should discard a local functor that contradicts a known record head"
    (fun () ->
      let source extra result =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Primitive
record Box (M : Set → Set) (A : Set) : Set where
  no-eta-equality
  field contents : M A
record Functor {b} (F : Set → Set b) : Set (lsuc b) where
  field map : ∀ {A B} → (A → B) → F A → F B
open Functor {{...}}
postulate
  instance boxMap : ∀ {M} → Functor (Box M)
%s
module _ {M F : Set → Set} {{fmap : Functor F}} {E : Set}
         (fold : F E → E) where
  test : Box M (F E) → Box M %s
  test s = map fold s
|}
          extra result
      in
      accepts ~bare:true (source "" "E");
      rejects ~bare:true (source "" "Nat") "No instance";
      rejects ~bare:true
        (source "  instance other : ∀ {M} → Functor (Box M)" "E")
        "candidates boxMap, other")
