let describe, require, fail = Test.(describe, require, fail)
let assert_eq, equal_string = Test.(assert_eq, equal_string)

let () =
  describe "resolutions" @@ fun it ->
  let modules =
    [
      ( "Lib",
        {|module Lib where

open import Agda.Builtin.Nat

-- | Doubles a number.
double : Nat → Nat
double n = n + n
|}
      );
    ]
  in
  let load name =
    match List.assoc_opt name modules with
    | Some text ->
        Check.Loaded (name ^ ".agda", Source.of_string text, Check.No_library)
    | None -> Check.Missing
  in
  let recorded = ref (Check.no_navigation ()) in
  let index_of ?(options = "") text =
    let text = options ^ text in
    let index = ref None in
    let result =
      Check.run ~path:"Main.agda" ~load
        ~navigate:(fun found ->
          recorded := found;
          index := Some (Check.navigation_index found))
        (Source.of_string text)
    in
    match !index with
    | Some index -> (text, index, result)
    | None -> fail "navigate was not called"
  in
  (* The byte offset of the [occurrence]th [marker] in [text], plus [shift]. *)
  let offset ?(occurrence = 1) ?(shift = 0) text marker =
    let size = String.length marker in
    let rec search index count =
      if index + size > String.length text then
        fail ("marker not found: " ^ marker)
      else if String.sub text index size = marker then
        if count = occurrence then index + shift
        else search (index + 1) (count + 1)
      else search (index + 1) count
    in
    search 0 1
  in
  let symbol_at ?occurrence ?shift (text, index, _) marker =
    match
      Navigation.find index ~offset:(offset ?occurrence ?shift text marker)
    with
    | Some occurrence -> occurrence.Navigation.symbol
    | None -> fail ("no occurrence at " ^ marker)
  in
  let span_at ?occurrence ?shift (text, index, _) marker =
    match
      Navigation.find index ~offset:(offset ?occurrence ?shift text marker)
    with
    | Some occurrence ->
        String.sub text occurrence.Navigation.start occurrence.length
    | None -> fail ("no occurrence at " ^ marker)
  in
  let site_text (symbol : Navigation.symbol) =
    match symbol.site with
    | Some site ->
        ( site.Navigation.path,
          String.sub (Source.bytes site.source) site.site_start site.site_length
        )
    | None -> fail ("no site for " ^ symbol.qualified)
  in
  let checked (_, _, result) =
    match result with
    | Ok _ -> ()
    | Error (diagnostic : Check.diagnostic) -> fail diagnostic.message
  in
  let builtins =
    index_of
      {|module Main where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

three : Nat
three = suc (suc (suc zero))

sum : Nat
sum = 3 + three

same : three ≡ 3
same = refl

Small : Set
Small = Nat
|}
  in
  it "should describe a builtin datatype with its binding and declaration"
    (fun () ->
      checked builtins;
      let nat = symbol_at builtins "Nat\nthree =" in
      equal_string ~expected:"Agda.Builtin.Nat.Nat" nat.qualified;
      assert_eq ~expected:Navigation.Datatype nat.kind;
      assert_eq ~expected:(Some "Set") nat.type_;
      assert_eq ~expected:[ "NATURAL" ] nat.builtins;
      assert_eq ~expected:(Some "Agda.Builtin.Nat") nat.module_name;
      assert_eq ~expected:("<builtin>/Agda.Builtin.Nat", "Nat") (site_text nat));
  it "should describe constructors, literals, and operator parts" (fun () ->
      let suc = symbol_at builtins "suc (suc (suc" in
      assert_eq ~expected:Navigation.Constructor suc.kind;
      assert_eq ~expected:[ "SUC" ] suc.builtins;
      assert_eq ~expected:(Some "Nat → Nat") suc.type_;
      let literal = symbol_at builtins "3 +" in
      assert_eq ~expected:Navigation.Literal literal.kind;
      equal_string ~expected:"3" literal.name;
      assert_eq ~expected:(Some "Nat") literal.type_;
      assert_eq ~expected:[ "NATURAL" ] literal.builtins;
      let plus = symbol_at builtins "+ three" in
      equal_string ~expected:"_+_" plus.name;
      assert_eq ~expected:(Some "Nat → Nat → Nat") plus.type_;
      assert_eq ~expected:[ "NATPLUS" ] plus.builtins;
      assert_eq ~expected:("<builtin>/Agda.Builtin.Nat", "_+_") (site_text plus);
      equal_string ~expected:"+" (span_at builtins "+ three"));
  it "should describe refl, a sort, and imported modules" (fun () ->
      let refl = symbol_at builtins "refl" in
      assert_eq ~expected:Navigation.Constructor refl.kind;
      equal_string ~expected:"Agda.Builtin.Equality.refl" refl.qualified;
      let equality = symbol_at builtins "≡ 3" in
      assert_eq ~expected:[ "EQUALITY" ] equality.builtins;
      let set = symbol_at builtins "Set\nSmall =" in
      assert_eq ~expected:Navigation.Sort set.kind;
      assert_eq ~expected:(Some "Set₁") set.type_;
      equal_string ~expected:"Agda.Primitive.Set" set.qualified;
      let header = symbol_at builtins "Main where" in
      assert_eq ~expected:Navigation.Module header.kind;
      equal_string ~expected:"Main" header.qualified;
      let imported = symbol_at builtins ~shift:2 "Agda.Builtin.Nat" in
      assert_eq ~expected:Navigation.Module imported.kind;
      equal_string ~expected:"Agda.Builtin.Nat" imported.qualified;
      assert_eq ~expected:"Agda.Builtin.Nat"
        (span_at builtins ~shift:8 "Agda.Builtin.Nat");
      assert_eq ~expected:"<builtin>/Agda.Builtin.Nat"
        (fst (site_text imported)));
  it "should index the declared names of the checked module" (fun () ->
      let three = symbol_at builtins "three :" in
      assert_eq ~expected:Navigation.Function three.kind;
      equal_string ~expected:"Main.three" three.qualified;
      assert_eq ~expected:(Some "Nat") three.type_;
      assert_eq ~expected:("Main.agda", "three") (site_text three);
      let clause = symbol_at builtins "three = suc" in
      equal_string ~expected:"Main.three" clause.qualified;
      let use = symbol_at builtins "three\n\nsame" in
      equal_string ~expected:"Main.three" use.qualified);
  it "should resolve imported files, their comments, and directives" (fun () ->
      let source =
        index_of
          {|module Main where

open import Agda.Builtin.Nat using (Nat; zero) renaming (suc to succ)
import Lib as L

four : Nat
four = L.double (succ (succ zero))
|}
      in
      checked source;
      let double = symbol_at source "double" in
      equal_string ~expected:"Lib.double" double.qualified;
      assert_eq ~expected:("Lib.agda", "double") (site_text double);
      assert_eq ~expected:(Some "Doubles a number.")
        (Option.bind double.site Navigation.documentation);
      let alias = symbol_at source "L.double" in
      assert_eq ~expected:Navigation.Module alias.kind;
      equal_string ~expected:"Lib" alias.qualified;
      equal_string ~expected:"L" (span_at source "L.double");
      let renamed = symbol_at source "succ (succ" in
      equal_string ~expected:"Agda.Builtin.Nat.suc" renamed.qualified;
      let target = symbol_at source "succ)" in
      equal_string ~expected:"Agda.Builtin.Nat.suc" target.qualified;
      let original = symbol_at source "suc to" in
      equal_string ~expected:"Agda.Builtin.Nat.suc" original.qualified;
      let listed = symbol_at source "Nat; zero" in
      equal_string ~expected:"Agda.Builtin.Nat.Nat" listed.qualified;
      let lib = symbol_at source "Lib as" in
      assert_eq ~expected:("Lib.agda", "Lib") (site_text lib));
  it "should resolve locals by scope, shadowing, and their types" (fun () ->
      let source =
        index_of
          {|module Main where

open import Agda.Builtin.Nat

pick : Nat → Nat → Nat
pick x y = (λ x → x) y
|}
      in
      checked source;
      let inner = symbol_at source "x) y" in
      assert_eq ~expected:Navigation.Variable inner.kind;
      equal_string ~expected:"x" inner.name;
      assert_eq ~expected:(Some "Nat") inner.type_;
      let site = Option.get inner.site in
      (* The binder of the lambda, not the clause's [x]. *)
      assert_eq
        ~expected:
          (offset
             (let text, _, _ = source in
              text)
             "x → x")
        site.site_start;
      let y = symbol_at source "y\n" in
      assert_eq ~expected:(Some "Nat") y.type_);
  it "should resolve records, fields, projections, and mixfix parts" (fun () ->
      let source =
        index_of
          {|module Main where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

record Pair : Set where
  constructor _,_
  field
    fst : Nat
    snd : Nat
open Pair

first : Pair → Nat
first p = p .fst

second : Pair → Nat
second p = snd p

if_then_else_ : Bool → Nat → Nat → Nat
if true then x else y = x
if false then x else y = y

choose : Bool → Nat
choose b = if b then first (1 , 2) else if b then 3 else 4
|}
      in
      checked source;
      let projection = symbol_at source "fst\n" in
      assert_eq ~expected:Navigation.Field projection.kind;
      equal_string ~expected:"Main.Pair.fst" projection.qualified;
      let prefix = symbol_at source "snd p" in
      assert_eq ~expected:Navigation.Field prefix.kind;
      let pair = symbol_at source "Pair → Nat\nfirst p" in
      assert_eq ~expected:Navigation.Record pair.kind;
      let comma = symbol_at source ", 2" in
      assert_eq ~expected:Navigation.Constructor comma.kind;
      equal_string ~expected:"_,_" comma.name;
      let outer_then = symbol_at source "then first" in
      equal_string ~expected:"Main.if_then_else_" outer_then.qualified;
      let inner_else = symbol_at source "else 4" in
      equal_string ~expected:"Main.if_then_else_" inner_else.qualified;
      let outer_else = symbol_at source "else if" in
      equal_string ~expected:"Main.if_then_else_" outer_else.qualified;
      let local = symbol_at source "b then first" in
      assert_eq ~expected:(Some "Bool") local.type_);
  it "should print signatures with their solved metavariables" (fun () ->
      let source =
        index_of
          {|module Main where

data Box (A : Set) : Set where
  box : A → Box A

unbox : ∀ {A} → Box A → A
unbox (box x) = x
|}
      in
      checked source;
      let unbox = symbol_at source "unbox (box" in
      assert_eq ~expected:(Some "{A : Set} → Box A → A") unbox.type_);
  it "should resolve record expression fields and projection clause heads"
    (fun () ->
      let source =
        index_of
          {|module Main where

open import Agda.Builtin.Nat

record Pair : Set where
  field
    fst : Nat
    snd : Nat
open Pair

made : Pair
made = record { fst = 1 ; snd = 2 }

defined : Pair
fst defined = 3
snd defined = 4

postfixed : Pair
postfixed .fst = 5
postfixed .snd = 6

sum : Pair → Nat
sum record { fst = a ; snd = b } = a
|}
      in
      checked source;
      let written = symbol_at source "fst = 1" in
      equal_string ~expected:"Main.Pair.fst" written.qualified;
      let second = symbol_at source "snd = 2" in
      equal_string ~expected:"Main.Pair.snd" second.qualified;
      let head = symbol_at source "fst defined" in
      assert_eq ~expected:Navigation.Field head.kind;
      equal_string ~expected:"Main.Pair.fst" head.qualified;
      let postfix = symbol_at source "snd = 6" in
      equal_string ~expected:"Main.Pair.snd" postfix.qualified;
      let pattern = symbol_at source "fst = a" in
      equal_string ~expected:"Main.Pair.fst" pattern.qualified);
  it "should locate a variable at the pattern or telescope that binds it"
    (fun () ->
      let source =
        index_of
          {|module Main where

const : (A B : Set) → A → B → A
const A B a b = a

twice : (A : Set) → (A → A) → A → A
twice A f = λ a → f (f a)
|}
      in
      checked source;
      let text, _, _ = source in
      let site marker ~occurrence =
        let symbol = symbol_at source marker ~occurrence in
        assert_eq ~expected:Navigation.Variable symbol.kind;
        (Option.get symbol.site).Navigation.site_start
      in
      assert_eq ~expected:(offset text "a b = a") (site "a\n" ~occurrence:1);
      assert_eq ~expected:(offset text "a → f (f a)") (site "a)" ~occurrence:1);
      assert_eq ~expected:(offset text "f = λ") (site "f (f" ~occurrence:1));
  it "should classify occurrences for highlighting without printing" (fun () ->
      let source =
        index_of
          {|module Main where

open import Agda.Builtin.Nat

postulate Thing : Set

pick : Nat → Nat
pick n = suc n
|}
      in
      checked source;
      let text, _, _ = source in
      let role marker =
        let start = offset text marker in
        match
          List.find_opt
            (fun (highlight : Navigation.highlight) -> highlight.offset = start)
            (Check.navigation_highlights !recorded)
        with
        | Some highlight ->
            (highlight.role, highlight.library, highlight.declaration)
        | None -> fail ("no highlight at " ^ marker)
      in
      assert_eq
        ~expected:(Navigation.Module, true, false)
        (role "Agda.Builtin.Nat");
      assert_eq ~expected:(Navigation.Postulate, false, true) (role "Thing");
      assert_eq ~expected:(Navigation.Sort, true, false) (role "Set\n");
      assert_eq ~expected:(Navigation.Function, false, true) (role "pick :");
      assert_eq ~expected:(Navigation.Datatype, true, false) (role "Nat →");
      assert_eq ~expected:(Navigation.Constructor, true, false) (role "suc n");
      assert_eq ~expected:(Navigation.Variable, false, false) (role "n\n"));
  it "should count bytes after multibyte UTF-8 names" (fun () ->
      let source =
        index_of
          {|module Main where

open import Agda.Builtin.Nat

𝔸α : Nat
𝔸α = zero

β : Nat
β = 𝔸α
|}
      in
      checked source;
      let use = symbol_at source "𝔸α\n" in
      equal_string ~expected:"Main.𝔸α" use.qualified;
      equal_string ~expected:"𝔸α" (span_at source ~shift:4 "𝔸α\n"));
  it "should index what was resolved before a failure, without changing it"
    (fun () ->
      let text =
        {|module Main where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

good : Nat
good = suc zero

bad : Nat
bad = true
|}
      in
      let source = index_of text in
      let good = symbol_at source "suc zero" in
      equal_string ~expected:"Agda.Builtin.Nat.suc" good.qualified;
      let bool = symbol_at source "true" in
      equal_string ~expected:"Agda.Builtin.Bool.true" bool.qualified;
      let _, _, result = source in
      let plain = Check.run ~path:"Main.agda" ~load (Source.of_string text) in
      match (result, plain) with
      | Error navigated, Error plain ->
          equal_string ~expected:plain.message navigated.message;
          assert_eq ~expected:plain.start navigated.start
      | _ -> fail "the check should fail in both runs");
  it "should give the interval and cubical primitives their bindings" (fun () ->
      let source =
        index_of
          {|{-# OPTIONS --cubical #-}
module Main where

open import Agda.Primitive.Cubical

flip : I → I
flip i = primINeg i
|}
      in
      checked source;
      let interval = symbol_at source "I → I" in
      assert_eq ~expected:[ "INTERVAL" ] interval.builtins;
      assert_eq
        ~expected:("<builtin>/Agda.Primitive.Cubical", "I")
        (site_text interval);
      let negation = symbol_at source "primINeg" in
      assert_eq ~expected:Navigation.Primitive negation.kind;
      assert_eq ~expected:(Some "I → I") negation.type_);
  it "should report an empty index for a source that does not parse" (fun () ->
      let _, index, result = index_of "module Main where\nx : = \n" in
      require (Result.is_error result) "the source should not parse";
      assert_eq ~expected:[] (Navigation.occurrences index))
