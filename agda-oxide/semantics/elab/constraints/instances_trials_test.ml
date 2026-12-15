let assert_eq, equal_int = Test.(assert_eq, equal_int)
let accepts, rejects = Source_cases.(accepts, rejects)
let classes = Instances_class_sources_test.classes

let register it =
  it "should distinguish indexed families from constant product instances"
    (fun () ->
      let source choices =
        {|
open import Agda.Builtin.Sigma using (Σ)
open import Agda.Builtin.Nat using (Nat; zero; suc)
data V (A : Set) : Nat → Set where
  nil : V A zero
record S (A : Set) : Set where
  field code : Nat
open S using (code)
instance
|}
        ^ choices
        ^ {|  pair : ∀ {A B : Set} → S (Σ A (λ _ → B))
  pair .code = suc zero
use : ∀ {A : Set} → ⦃ S A ⦄ → A → Nat
use ⦃ s ⦄ _ = code s
open import Agda.Builtin.Equality using (_≡_; refl)
dependent : ∀ {A} (x : Σ Nat (V A)) → use x ≡ zero
dependent x = refl
constant : ∀ {A B} (x : Σ A (λ _ → B)) → use x ≡ suc zero
constant x = refl
|}
      in
      let single =
        {|  single : ∀ {A} → S (Σ Nat (V A))
  single .code = zero
|}
      in
      accepts (source single);
      rejects (source "") "No instance";
      rejects
        (source
           (single
          ^ {|  second : ∀ {A} → S (Σ Nat (V A))
  second .code = suc zero
|}))
        "candidates single, second");
  it "should search once the expected type fixes the goal" (fun () ->
      accepts
        (classes
       ^ {|
chosen : Eq ℕ
chosen = it

same : (1 == 1) ≡ true
same = refl
|}));
  it "should use rigid constructor operand types only during instance trials"
    (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let source field =
        {|
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Unit : Set where unit : Unit

Choose : Bool → Set
Choose false = Unit
Choose true = Bool

record Pair (A B : Set) : Set where
  constructor _,_
  field first : A
        second : B

record Tagged (b : Bool) (A : Set) : Set where
  constructor _,_
  field first : A
        second : |}
        ^ field
        ^ {|

record Flag (A : Set) : Set where
  field number : Nat

dispatch : {A : Set} → A → ⦃ Flag A ⦄ → Nat
dispatch _ ⦃ candidate ⦄ = Flag.number candidate
|}
      in
      let pair = "  pair : Flag (Pair Bool Bool)\n  pair .Flag.number = zero\n"
      and tagged =
        "  tagged : Flag (Tagged true Bool)\n  tagged .Flag.number = suc zero\n"
      and char = "  char : Flag Char\n  char .Flag.number = suc (suc zero)\n" in
      let call field instances =
        source field ^ "\ninstance\n" ^ instances
        ^ {|

witness : Nat
witness = dispatch (true , true)
|}
      in
      let result number =
        "\nverdict : witness ≡ " ^ number ^ "\nverdict = refl\n"
      in
      accepts ~bare:true ~options
        (call "Unit" (pair ^ tagged ^ char) ^ result "zero");
      rejects ~bare:true ~options
        (call "Unit" (tagged ^ char))
        "No instance of type Flag";
      rejects ~bare:true ~options
        (call "Bool" (pair ^ tagged))
        "candidates pair, tagged";
      accepts ~bare:true ~options (call "Choose b" tagged ^ result "suc zero");
      rejects ~bare:true ~options
        (call "Choose b" (pair ^ tagged))
        "candidates pair, tagged";
      rejects ~bare:true ~options
        (source "Unit" ^ "\nbare : (true , true) ≡ (true , true)\nbare = refl\n")
        "ambiguous constructor");
  it "should fill the instance arguments of a candidate recursively" (fun () ->
      let lists =
        {|
instance
  eqList : {A : Set} → {{Eq A}} → Eq (List A)
  eqList = record { eq = eqListBy }
|}
      in
      accepts
        (classes ^ lists
       ^ {|
different : ((1 ∷ 2 ∷ []) == (1 ∷ [])) ≡ false
different = refl
|});
      rejects
        (classes ^ lists
       ^ {|
wrong : ((1 ∷ 2 ∷ []) == (1 ∷ 2 ∷ [])) ≡ false
wrong = refl
|})
        "!=<");
  it "should reject a goal that two candidates solve" (fun () ->
      rejects
        (classes
       ^ {|
instance
  eqNat′ : Eq ℕ
  eqNat′ = record { eq = λ _ _ → true }

choice : Bool
choice = 1 == 2
|}
        )
        "Resolve instance argument");
  it "should cut off a looping candidate at the search depth" (fun () ->
      rejects
        (classes
       ^ {|
postulate X : Set

instance
  loop : {A : Set} → {{Eq A}} → Eq A
  loop {{e}} = e

needed : Eq X
needed = it
|}
        )
        "instance search depth exhausted");
  it "should charge fields duplicated by recursive instance trials" (fun () ->
      let check max_steps child =
        let source =
          Printf.sprintf
            {|{-# OPTIONS --backtracking-instance-search --instance-search-depth=12 #-}
module Demo where

data Tree : Set where
  leaf : Tree
  wrap : Tree → Tree
  fork : Tree → Tree → Tree

data C (t : Tree) : Set where
  witness : C t

instance
  loop : ∀ {t} → {{_ : C (wrap %s)}} → C (wrap t)
  loop = witness

run : ∀ {t} → {{_ : C t}} → Tree
run {t} = t

test : Tree
test = run {wrap _}
|}
            child
        in
        Result.get_error
          (Check.run ~max_steps ~path:"Demo.agda" (Source.of_string source))
      in
      let depth diagnostic =
        assert_eq ~expected:Check.Typing diagnostic.Check.kind;
        Test.require
          (String.starts_with ~prefix:"instance search depth exhausted"
             diagnostic.message)
          diagnostic.message
      in
      depth (check 1_000 "t");
      assert_eq ~expected:Check.Resource (check 1_000 "(fork t t)").kind;
      depth (check 100_000 "(fork t t)"));
  it "should never use an instance that takes an explicit argument" (fun () ->
      rejects
        (classes
       ^ {|
instance
  constant : Bool → Eq Bool
  constant b = record { eq = λ _ _ → b }

used : Eq Bool
used = it
|}
        )
        "No instance of type");
  let overlap pragmas =
    classes
    ^ {|
postulate
  C : Set → Set → Set
  instance
    CIa : {a : Set} → C ℕ a
    CaI : {a : Set} → C a ℕ
|}
    ^ pragmas ^ {|
pick : C ℕ ℕ
pick = it
|}
  in
  it "should resolve overlap only as the overlap pragmas allow" (fun () ->
      rejects (overlap "") "Resolve instance argument";
      rejects (overlap "{-# OVERLAPS CIa CaI #-}\n") "Resolve instance argument";
      accepts (overlap "{-# OVERLAPS CIa #-}\n{-# INCOHERENT CaI #-}\n");
      let general =
        classes
        ^ {|
postulate
  D : Set → Set
  instance
    anything : {a : Set} → D a
    numbers : D ℕ
|}
      in
      rejects (general ^ "pick : D ℕ\npick = it\n") "Resolve instance argument";
      accepts
        (general ^ "{-# OVERLAPPABLE anything #-}\npick : D ℕ\npick = it\n"));
  it "should distinguish a postulated type constructor from a datatype"
    (fun () ->
      let map = "postulate Map : Set → Set → Set\n" in
      let instances =
        {|
record Foldable (T : Set → Set) : Set₁ where
  field test : {A : Set} → A → T A → Bool
open Foldable ⦃...⦄
instance
  list : Foldable List
  list = record { test = λ _ _ → true }
  table : {K : Set} → Foldable (Map K)
  table = record { test = λ _ _ → false }
|}
      in
      let on_list =
        {|
onList : {K : Set} → K → List K → Bool
onList key items = test key items
|}
      in
      accepts
        (map ^ instances ^ on_list
       ^ {|
onMap : {K A : Set} → A → Map K A → Bool
onMap value items = test value items
list-result : {K : Set} (x : K) (xs : List K) → onList x xs ≡ true
list-result x xs = refl
map-result : {K A : Set} (x : A) (xs : Map K A) → onMap x xs ≡ false
map-result x xs = refl
|}
        );
      rejects
        (map ^ instances
       ^ "  other : Foldable List\n  other = record { test = λ _ _ → false }\n"
       ^ on_list)
        "candidates list, other";
      rejects ~options:"{-# OPTIONS --rewriting #-}\n"
        (map
       ^ {|
open import Agda.Builtin.Equality.Rewrite
postulate collapse : (A : Set) → Map Bool A ≡ List A
{-# REWRITE collapse #-}
|}
       ^ instances ^ on_list)
        "candidates list, table");
  (* Conformance with InstanceExamples in instances.agda (record 0487), on
     cases where its order-independent rule and Agda's incremental overlap
     resolution agree: an overlapping candidate wins in either declaration
     order, and does not settle two other candidates that both fit. *)
  it "should choose instances as the instance choice model in either order"
    (fun () ->
      let declare candidates =
        classes ^ "postulate\n  D : Set → Set\n  instance\n" ^ candidates
        ^ "{-# OVERLAPPABLE anything #-}\npick : D ℕ\npick = it\n"
      in
      let anything = "    anything : {a : Set} → D a\n" in
      let numbers = "    numbers : D ℕ\n" in
      accepts (declare (anything ^ numbers));
      accepts (declare (numbers ^ anything));
      rejects
        (declare (anything ^ numbers ^ "    others : D ℕ\n"))
        "Resolve instance argument");
  it "should depend on the order as the overlap insertion model does" (fun () ->
      (* [OverlapExamples] in instances.agda (decision 0502): the overlap
         relation is not transitive here, and pinned Agda 2.8.0 accepts
         five declaration orders but reports the sixth ambiguous. *)
      let declare candidates =
        classes ^ "postulate\n  D : Set → Set\n  instance\n"
        ^ String.concat "" candidates
        ^ "{-# OVERLAPS middle #-}\npick : D (D ℕ)\npick = it\n"
      in
      let most = "    most : D (D ℕ)\n" in
      let middle = "    middle : {a : Set} → D (D a)\n" in
      let anything = "    anything : {a : Set} → D a\n" in
      List.iter
        (fun order -> accepts (declare order))
        [
          [ most; middle; anything ];
          [ most; anything; middle ];
          [ middle; most; anything ];
          [ middle; anything; most ];
          [ anything; middle; most ];
        ];
      rejects (declare [ anything; most; middle ]) "Resolve instance argument");
  it "should resolve every small overlap relation as the insertion model does"
    (fun () ->
      (* [OverlapInsertion.resolve] in instances.agda (decision 0502),
         transcribed clause by clause. The relations range over every
         irreflexive and asymmetric overlap relation and every overlapping
         flag on up to five candidates, so every declaration order of
         those candidates is covered too. *)
      let model ~overlaps ~overlapping candidates =
        let retire keep older (items, guards) =
          if keep then (items, guards) else (items, older :: guards)
        in
        let dropped stop guards newer olds =
          if stop then (olds, guards)
          else
            (List.filter (fun x -> not (overlaps newer x)) olds, newer :: guards)
        in
        let rec insert_new guards newer = function
          | [] -> ([ newer ], guards)
          | older :: olds ->
              let rest () = insert_new guards newer olds in
              if overlaps newer older then
                retire
                  ((not (overlapping newer)) && overlapping older)
                  older (rest ())
              else if overlaps older newer then
                dropped
                  (overlapping older || not (overlapping newer))
                  guards newer (older :: olds)
              else
                let items, guards = rest () in
                (older :: items, guards)
        in
        let insert newer (items, guards) =
          if List.exists (fun g -> overlaps g newer) guards then (items, guards)
          else insert_new guards newer items
        in
        fst (List.fold_right insert candidates ([], []))
      in
      let ticks = ref 0 in
      let cases = ref 0 in
      for size = 1 to 5 do
        let candidates = List.init size Fun.id in
        let pairs =
          List.concat_map
            (fun i ->
              List.filter_map
                (fun j -> if i < j then Some (i, j) else None)
                candidates)
            candidates
        in
        let relations = List.fold_left (fun count _ -> count * 3) 1 pairs in
        for relation = 0 to relations - 1 do
          let table = Array.make_matrix size size false in
          ignore
            (List.fold_left
               (fun code (i, j) ->
                 (match code mod 3 with
                 | 1 -> table.(i).(j) <- true
                 | 2 -> table.(j).(i) <- true
                 | _ -> ());
                 code / 3)
               relation pairs);
          let overlaps newer older = table.(newer).(older) in
          for flags = 0 to (1 lsl size) - 1 do
            let overlapping c = flags land (1 lsl c) <> 0 in
            incr cases;
            assert_eq
              ~expected:(model ~overlaps ~overlapping candidates)
              (Instances.insert_overlapping ~overlaps ~overlapping
                 ~tick:(fun () -> incr ticks)
                 candidates)
          done
        done
      done;
      equal_int ~expected:1_901_462 !cases;
      equal_int ~expected:9_495_170 !ticks);
  it
    "should open modules inside instance blocks without registering their names"
    (fun () ->
      let source =
        {|
record Box : Set where
  field value : ℕ
read : ⦃ Box ⦄ → ℕ
read ⦃ box ⦄ = Box.value box
|}
      in
      accepts
        (source
       ^ {|
instance
  open Box renaming (value to v)
  one : Box
  one .v = 1
proof : read ≡ 1
proof = refl
outside : v one ≡ 1
outside = refl
|}
        );
      let local =
        source
        ^ {|
local : ℕ
local =
  let instance
        open Box
        b : Box
        b = record { value = 2 }
  in read
proof : local ≡ 2
proof = refl
|}
      in
      accepts local;
      rejects (local ^ "leak : ℕ\nleak = read\n") "No instance of type Box";
      rejects
        (source
       ^ {|
module M where
  one : Box
  one = record { value = 1 }
instance
  open M
  b : Bool
  b = true
bad : ℕ
bad = read
|}
        )
        "No instance of type Box";
      rejects
        (source ^ "instance\n  open Missing\n  one : Box\n  one .value = 1\n")
        "no module Missing in scope");
  it "should check instance postulates in source order" (fun () ->
      let source =
        {|
record Box : Set where
  field value : ℕ
read : ⦃ Box ⦄ → ℕ
read ⦃ box ⦄ = Box.value box
module M where
  C : Set
  C = Box
instance
|}
      in
      accepts (source ^ "  open M\n  postulate one : C\ngood : ℕ\ngood = read\n");
      rejects (source ^ "  postulate one : C\n  open M\n") "not in scope: C";
      rejects
        (source
       ^ "  offered : Box\n  offered = later\n  postulate later : Box\n")
        "not in scope: later");
  it "should open a module without registering its values as instances"
    (fun () ->
      let modules =
        [
          ( "Choices",
            {|module Choices where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
plain : Nat
plain = 2
|}
          );
        ]
      in
      let body =
        {|instance
  open import Choices
  yes : Bool
  yes = true

get : {A : Set} → {{A}} → A
get {{x}} = x

answer : Bool
answer = get

example : ℕ
example = plain
|}
      in
      accepts ~modules body;
      rejects ~modules (body ^ "bad : ℕ\nbad = get\n") "No instance of type";
      rejects ~modules "instance\n  v : ℕ\n  v = plain\n  open import Choices\n"
        "not in scope: plain");
  it "should register opaque instances without revealing their bodies"
    (fun () ->
      let source unfolding target =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
instance opaque
  choice : Bool
  choice = true
get : {{b : Bool}} → Bool
get {{b}} = b
same : get ≡ choice
same = refl
instance opaque
  %s
  proof : choice ≡ %s
  proof = refl
|}
          unfolding target
      in
      let visible = source "unfolding choice" in
      accepts ~bare:true (visible "true");
      rejects ~bare:true (visible "false") "true ≡ true !=< true ≡ false";
      rejects ~bare:true (source "" "true") "choice ≡ choice !=< choice ≡ true";
      rejects ~bare:true
        (visible "true" ^ "outside : get ≡ true\noutside = refl\n")
        "choice ≡ choice !=< choice ≡ true");
  it "should name the forms of an instance block that are not supported"
    (fun () ->
      (* Pinned Agda accepts an anonymous instance with a signature, as
         agx now does, and a definition whose signature is outside the
         block, which agx refuses as unsupported rather than checking it
         differently. *)
      accepts "instance\n  _ : ℕ\n  _ = 0\n  _ : Bool\n  _ = true\n";
      rejects "k : ℕ\ninstance\n  k = 0\n"
        "unsupported: an instance with a signature outside its block";
      (* Pinned Agda warns that the block has no effect here. *)
      rejects "instance\n  data X : Set where\n"
        "unsupported: this declaration in an instance block");
  it "should use the instance fields of record variables" (fun () ->
      let generator =
        {|
record Positive (n : ℕ) : Set where
  field half : ℕ

record Generator : Set where
  field
    modulus : ℕ
    {{positive}} : Positive modulus

halve : (n : ℕ) {{_ : Positive n}} → ℕ
halve n {{p}} = Positive.half p

record Pair : Set where
  field
    left right : Generator
|}
      in
      accepts
        (generator
       ^ {|
use : Generator → ℕ
use g = halve (Generator.modulus g)

first : Pair → ℕ
first p = halve (Generator.modulus (Pair.left p))
|}
        );
      rejects
        (generator
       ^ {|
twice : (g : Generator) → {{Positive (Generator.modulus g)}} → ℕ
twice g = halve (Generator.modulus g)
|}
        )
        "Resolve instance argument");
  it "should search the instance arguments of candidates when backtracking"
    (fun () ->
      let membership =
        classes
        ^ {|
postulate
  _∈_ : {A : Set} (x : A) → List A → Set
  instance
    here : {A : Set} {x : A} {xs : List A} → x ∈ (x ∷ xs)
    there : {A : Set} {x y : A} {xs : List A} → {{x ∈ xs}} → x ∈ (y ∷ xs)

found : 3 ∈ (1 ∷ 2 ∷ 3 ∷ 4 ∷ [])
found = it
|}
      in
      rejects membership "Resolve instance argument";
      accepts ~options:"{-# OPTIONS --backtracking-instance-search #-}\n"
        membership;
      rejects ~options:"{-# OPTIONS --backtracking-instance-search #-}\n"
        (membership ^ "missing : 5 ∈ (1 ∷ [])\nmissing = it\n")
        "No instance of type");
  it "should search under the hidden binders of an instance goal" (fun () ->
      accepts
        {|
record Default (A : Set) : Set where
  field default : A

instance
  dFun : {A : Set} → Default (A → ℕ)
  dFun = record { default = λ _ → 1 }

use : {{d : {A : Set} → Default (A → ℕ)}} → ℕ
use {{d}} = Default.default (d {ℕ}) 0

hiddenGoal : use ≡ 1
hiddenGoal = refl
|});
  it "should preserve ambiguity under the hidden binders of a goal" (fun () ->
      rejects
        {|
record C (A : Set) : Set where
  field number : ℕ
instance
  a : {A : Set} → C A
  a = record { number = 0 }
  b : {A : Set} → C A
  b = record { number = 1 }
use : {{d : {A : Set} → C A}} → ℕ
use {{d}} = C.number (d {ℕ})
goal : ℕ
goal = use
|}
        "Resolve instance argument");
  it "should refuse an instance goal that has no class head" (fun () ->
      rejects "f : {{n : ℕ → ℕ}} → ℕ\nf {{n}} = n 0\ng : ℕ\ng = f\n"
        "instance search needs a goal whose type is a datatype, record, \
         postulate, or variable";
      rejects "f : {{s : Set}} → ℕ\nf = 0\ng : ℕ\ng = f\n"
        "instance search needs a goal whose type is a datatype, record, \
         postulate, or variable")
