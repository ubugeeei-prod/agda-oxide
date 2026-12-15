module OutputTest = Hir_output_test

let describe, equal_string, equal_int = Test.(describe, equal_string, equal_int)
let fail, require = Test.(fail, require)
let sample, checked, rendered = OutputTest.(sample, checked, rendered)

let () =
  describe "hir-dump" @@ fun it ->
  it "should render a checked module with dependent binders and case trees"
    (fun () ->
      let result = checked sample in
      let remaining = Check.remaining_steps result in
      let actual = rendered result in
      Snap.check ~file:".snap/hir_dump.snap"
        ~path:"agda-oxide/semantics/dump/.snap/hir_dump.snap" actual;
      equal_string ~expected:actual (rendered result);
      equal_int ~expected:remaining (Check.remaining_steps result));
  it "should be independent of absolute source path and arena addresses"
    (fun () ->
      let first = checked ~path:"/one/build/Demo.agda" sample |> rendered in
      let again =
        checked ~path:"/somewhere/else/Demo.agda" sample |> rendered
      in
      equal_string ~expected:first again);
  OutputTest.register_names it;
  it
    "should group application arguments, binder domains, and projection \
     receivers" (fun () ->
      let lines =
        checked
          {|
module Demo where
chain : {A : Set} (f g : A → A) (x : A) → A
chain f g x = f (g x)

apply : {A : Set} (f : A → A → A) (x : A) → A
apply f x = f x x

with-id : {A : Set} (f : (A → A) → A) → A
with-id f = f (λ x → x)

data Bit : Set where
  zero : Bit

record Wrap : Set where
  field
    content : Bit
open Wrap

id-record : Wrap → Wrap
id-record w = w

project : Wrap → Bit
project w = (id-record w) .content
|}
        |> rendered |> String.split_on_char '\n'
      in
      require
        (List.mem
           "fn @Demo.chain : {A : Set[@lzero]} → (f : (_ : %0) → %1) → (g : (_ \
            : %1) → %2) → (x : %2) → %3 {"
           lines)
        "a binder domain or codomain lost its arrow grouping";
      require
        (List.mem "  return %2 (%1 %0)" lines)
        "right application lost parentheses";
      require
        (List.mem "  return %1 %0 %0" lines)
        "left application was not flattened";
      require
        (List.mem "  return %0 (λ (x) → %0)" lines)
        "lambda argument lost parentheses";
      require
        (List.mem "  return (@Demo.id-record %0) .[@Demo.Wrap.content, 0]" lines)
        "projection receiver lost parentheses");
  it "should retain the value of a checked natural literal" (fun () ->
      let text =
        checked
          {|module Demo where
data Nat : Set where
  zero : Nat
  suc : Nat → Nat
{-# BUILTIN NATURAL Nat #-}
answer : Nat
answer = 42
|}
        |> rendered
      in
      require
        (List.mem "  return 42" (String.split_on_char '\n' text))
        "the definition body did not retain the natural literal");
  it "should render checked conversion primitives and solved word literals"
    (fun () ->
      let lines =
        checked ~path:"Words.agda"
          {|
module Words where
open import Agda.Builtin.Char.Properties
open import Agda.Builtin.String.Properties
open import Agda.Builtin.Word
open import Agda.Builtin.Word.Properties
open import Agda.Builtin.Float.Properties
open import Agda.Builtin.Reflection.Properties
open import Agda.Builtin.Equality
same : primWord64FromNat 4294967296 ≡ _
same = refl
|}
        |> rendered |> String.split_on_char '\n'
      in
      List.iter
        (fun suffix ->
          require
            (List.exists (String.ends_with ~suffix) lines)
            ("missing " ^ suffix))
        [
          "= word64-type";
          "= word64-from-nat";
          "= word64-to-nat";
          "= word64-to-nat-injective[#Agda.Builtin.Equality.refl]";
          "= char-to-nat-injective[#Agda.Builtin.Equality.refl]";
          "= string-to-list-injective[#Agda.Builtin.Equality.refl]";
          "= string-from-list-injective[#Agda.Builtin.Equality.refl]";
          "= float-to-word64-injective[#Agda.Builtin.Equality.refl]";
          "= meta-to-nat-injective[#Agda.Builtin.Equality.refl]";
          "= name-to-word64s-injective[#Agda.Builtin.Equality.refl]";
          "= word64[4294967296]";
        ]);
  it "should render name literals and the reflection primitives" (fun () ->
      let lines =
        checked ~path:"Names.agda"
          {|
module Names where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
same : primQNameEquality (quote Name) (quote Name) ≡ _
same = refl
|}
        |> rendered |> String.split_on_char '\n'
      in
      List.iter
        (fun fragment ->
          require
            (List.exists (fun line -> Test.contains line fragment) lines)
            ("missing " ^ fragment))
        [
          "= name-equal"; "= name-less"; "= show-name"; "= unevaluated"; "name[";
        ]);
  it "should snapshot literal branches, scoped bindings, and solved values"
    (fun () ->
      let source =
        {|{-# OPTIONS --safe --without-K #-}

module Values where

open import Agda.Builtin.Nat using (Nat; suc; _+_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primShowChar; primShowString; primStringToList)
open import Agda.Builtin.Int using (primShowInteger)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; _∷_; [])
open import Agda.Builtin.Strict using (primForceLemma)

classify : String → Nat
classify "" = 1
classify "猫😀" = 2
classify _ = 0

character : Char → Nat
character '猫' = 1
character _ = 0

escaped : primShowChar '\n' ≡ "'\\n'"
escaped = refl

quoted : primShowString "\\\"\DEL\n" ≡ "\"\\\\\\\"\\DEL\\n\""
quoted = refl

singleton : List Char
singleton = '猫' ∷ []

bound : Nat → Nat
bound n using next ← suc n = next

to-list : primStringToList "猫" ≡ ('猫' ∷ [])
to-list = refl

module OperatorShadowing where
  _>>=_ : {A B : Set} → A → (A → B) → B
  x >>= k = k x

  _>>_ : Nat → Nat → Nat
  x >> y = x + y

  sequence-shadowing : (do
    _>>_ ← (λ (_ _ : Nat) → 7)
    1
    2) ≡ 7
  sequence-shadowing = refl

record Based : Set₁ where
  field
    Carrier : Set
    elem : Carrier

record Wrapped (base : Based) : Set where
  field
    index : Nat
  module Elem where
    open Based base public

variable source : Based

keep : (r : Wrapped source) (open Wrapped r) →
       Nat → Elem.elem ≡ Elem.elem → Based.elem source ≡ Based.elem source
keep r n proof = proof

nat : Based
nat = record { Carrier = Nat ; elem = 0 }

wrapped : Wrapped nat
wrapped = record { index = 0 }

opened : keep wrapped 0 refl ≡ refl
opened = refl
|}
      in
      let lines =
        checked ~path:"Values.agda" source
        |> rendered |> String.split_on_char '\n'
      in
      (* Keep the selected primitive descriptors and the fixture's complete
         declaration and metavariable sections. *)
      let builtin line =
        String.starts_with ~prefix:"primitive @Agda.Builtin.Char.primCharType "
          line
        || String.starts_with
             ~prefix:"primitive @Agda.Builtin.Int.primShowInteger " line
        || String.starts_with
             ~prefix:"primitive @Agda.Builtin.Strict.primForceLemma " line
      in
      let rec fixture_lines = function
        | [] -> fail "missing the checked literal dispatch"
        | line :: _ as rest
          when String.starts_with ~prefix:"fn @Values.classify " line ->
            rest
        | _ :: rest -> fixture_lines rest
      in
      let actual =
        String.concat "\n"
          (List.filter builtin lines @ ("" :: fixture_lines lines))
      in
      Snap.check ~file:".snap/literal_values.snap"
        ~path:"agda-oxide/semantics/dump/.snap/literal_values.snap" actual);
  OutputTest.register_limits it;
  it "should print the omega universe of a checked axiom" (fun () ->
      let text =
        checked
          "module Demo where\n\
           open import Agda.Primitive\n\
           postulate Large : Setω\n"
        |> rendered
      in
      require
        (List.mem "axiom @Demo.Large : Setω[0]"
           (String.split_on_char '\n' text))
        "the omega universe was omitted from the axiom type");
  it "should render copattern trees and the level and omega universes"
    (fun () ->
      (* Pinned Agda 2.8.0 checks this module. *)
      let lines =
        checked ~path:"Shapes.agda"
          {|{-# OPTIONS --level-universe --guardedness #-}
module Shapes where
open import Agda.Primitive

L : LevelUniv
L = Level

record Stream (A : Set) : Set where
  coinductive
  field
    head : A
    tail : Stream A
open Stream

repeat : {A : Set} → A → Stream A
head (repeat x) = x
tail (repeat x) = repeat x

big : Setω₁
big = Setω
|}
        |> rendered |> String.split_on_char '\n'
      in
      List.iter
        (fun expected ->
          require (List.mem expected lines) ("missing line " ^ expected))
        [
          "fn @Shapes.L : LevelUniv {";
          "  copattern @Shapes.Stream [@Shapes.repeat-head, \
           @Shapes.repeat-tail]";
          "fn @Shapes.big : Setω[1] {";
          "  return Setω[0]";
        ]);
  it "should print the proposition omega universe of a checked axiom" (fun () ->
      let text =
        checked
          "{-# OPTIONS --prop #-}\n\
           module Demo where\n\
           open import Agda.Primitive\n\
           postulate Proofs : Propω\n"
        |> rendered
      in
      require
        (List.mem "axiom @Demo.Proofs : Propω[0]"
           (String.split_on_char '\n' text))
        "the proposition omega universe was omitted from the axiom type");
  it "should render every sort that a metavariable solution can be" (fun () ->
      (* Pinned Agda 2.8.0 checks this module. *)
      let lines =
        checked ~path:"Sorts3.agda"
          {|{-# OPTIONS --prop --sized-types #-}
module Sorts3 where
open import Agda.Primitive
open import Agda.Builtin.Size
postulate
  P : Prop
  p : P
  Q : Propω
wrap : (A : Set₁) → A → A
wrap _ x = x
wrapω : (A : Setω) → A → A
wrapω _ x = x
wrapω₁ : (A : Setω₁) → A → A
wrapω₁ _ x = x
wrapω₂ : (A : Setω₂) → A → A
wrapω₂ _ x = x
prop : Prop
prop = wrap _ P
size : SizeUniv
size = wrapω _ Size
propω : Propω
propω = wrapω₁ _ Q
omega : Setω₁
omega = wrapω₂ _ Setω
|}
        |> rendered |> String.split_on_char '\n'
      in
      List.iter
        (fun suffix ->
          require
            (List.exists
               (fun line ->
                 String.starts_with ~prefix:"?" line
                 && String.ends_with ~suffix line)
               lines)
            ("missing solution " ^ suffix))
        [ "= Prop[level[0]]"; "= SizeUniv"; "= Propω[0]"; "= Setω[1]" ];
      (* Pinned Agda 2.8.0 checks this module too. *)
      let lines =
        checked ~path:"Levels.agda"
          {|{-# OPTIONS --level-universe #-}
module Levels where
open import Agda.Primitive
wrap : (A : Set₁) → A → A
wrap _ x = x
u : LevelUniv
u = wrap _ Level
|}
        |> rendered |> String.split_on_char '\n'
      in
      require
        (List.exists
           (fun line ->
             String.starts_with ~prefix:"?" line
             && String.ends_with ~suffix:"= LevelUniv" line)
           lines)
        "missing solution = LevelUniv");
  it "should name each natural builtin and render sorts written as terms"
    (fun () ->
      (* Pinned Agda 2.8.0 checks this module. *)
      let lines =
        checked ~path:"Builtins.agda"
          {|{-# OPTIONS --prop --sized-types #-}
module Builtins where
open import Agda.Primitive
open import Agda.Builtin.Nat
open import Agda.Builtin.Size
P : Set₁
P = Prop
Z : SizeUniv
Z = Size
lift : (ℓ : Level) → Set (lsuc ℓ)
lift ℓ = Set ℓ
|}
        |> rendered |> String.split_on_char '\n'
      in
      List.iter
        (fun (prefix, suffix) ->
          require
            (List.exists
               (fun line ->
                 String.starts_with ~prefix line
                 && String.ends_with ~suffix line)
               lines)
            ("missing " ^ prefix ^ " … " ^ suffix))
        [
          ("fn @Agda.Builtin.Nat._-_ :", "[builtin=nat-minus] {");
          ("fn @\"Agda.Builtin.Nat._==_\" :", "[builtin=nat-equal] {");
          ("fn @\"Agda.Builtin.Nat._<_\" :", "[builtin=nat-less] {");
          ("fn @Agda.Builtin.Nat.div-helper :", "[builtin=nat-div-helper] {");
          ("fn @Agda.Builtin.Nat.mod-helper :", "[builtin=nat-mod-helper] {");
          ("fn @Builtins.P : Set[@lsuc @lzero] {", "");
          ("  return Prop[@lzero]", "");
          ("fn @Builtins.Z : @Agda.Builtin.Size.SizeUniv {", "");
          ("fn @Builtins.lift : (ℓ : @Level) → Set[@lsuc %0] {", "");
          ("  return Set[%0]", "");
        ]);
  it "should name each cubical primitive" (fun () ->
      let lines =
        checked ~path:"Cubical.agda"
          "{-# OPTIONS --cubical #-}\n\
           module Cubical where\n\
           open import Agda.Primitive.Cubical\n\
           open import Agda.Builtin.Cubical.Path\n\
           open import Agda.Builtin.Cubical.Sub\n"
        |> rendered |> String.split_on_char '\n'
      in
      List.iter
        (fun (name, operation) ->
          let prefix = "primitive @Agda." ^ name ^ " : " in
          require
            (List.exists
               (fun line ->
                 String.starts_with ~prefix line
                 && String.ends_with ~suffix:(" = " ^ operation) line)
               lines)
            ("missing " ^ name ^ " = " ^ operation))
        [
          ("Primitive.Cubical.I", "interval");
          ("Primitive.Cubical.i0", "interval-zero");
          ("Primitive.Cubical.i1", "interval-one");
          ("Primitive.Cubical.primIMin", "interval-min");
          ("Primitive.Cubical.primIMax", "interval-max");
          ("Primitive.Cubical.primINeg", "interval-negation");
          ("Primitive.Cubical.primPOr", "partial-union");
          ("Primitive.Cubical.primComp", "composition");
          ("Primitive.Cubical.primTransp", "transport");
          ("Primitive.Cubical.primHComp", "homogeneous-composition");
          ("Primitive.Cubical.PathP.apply", "path-apply");
          ("Builtin.Cubical.Sub.primSubOut", "sub-out");
        ]);
  it "should render a quoted copy by its spelling and stamp" (fun () ->
      (* Pinned Agda 2.8.0 checks this module. *)
      let lines =
        checked ~path:"Copies.agda"
          {|module Copies where
open import Agda.Builtin.Reflection
module M where
  postulate x : Set
module N = M
q : Name
q = quote N.x
|}
        |> rendered |> String.split_on_char '\n'
      in
      require
        (List.mem "  return name[\"Copies.N.x\" 0]" lines)
        "missing the copied name literal");
  OutputTest.register_overrides it;
  it "should snapshot universe levels and solved level values" (fun () ->
      let text =
        checked ~path:"Sorts.agda"
          {|module Sorts where
open import Agda.Primitive
id : {ℓ : Level} {A : Set ℓ} → A → A
id x = x
large : Set₁
large = id Set
lifted : (ℓ : Level) → Set (lsuc (ℓ ⊔ lzero))
lifted ℓ = id (Set ℓ)
|}
        |> rendered
      in
      Snap.check ~file:".snap/sorts.snap"
        ~path:"agda-oxide/semantics/dump/.snap/sorts.snap" text)
