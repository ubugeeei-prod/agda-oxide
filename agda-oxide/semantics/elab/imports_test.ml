let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)
let assert_eq = Test.assert_eq

let () =
  describe "imports" @@ fun it ->
  let lib =
    ( "Lib",
      {|module Lib where
data Colour : Set where
  red green blue : Colour
infixr 5 _then_
_then_ : Colour → Colour → Colour
red then c = c
c then _ = c
module Inner where
  favourite : Colour
  favourite = blue
private
  secret : Colour
  secret = red
|}
    )
  in

  let modules = [ lib ] in

  it "should reject a second literal converter at its import" (fun () ->
      List.iter
        (fun type_ ->
          let converter = "From" ^ type_ in
          let builtin = String.uppercase_ascii converter in
          let definition =
            Printf.sprintf
              "module Own where\n\
               open import Agda.Builtin.%s using (%s)\n\
               from : %s → %s\n\
               from x = x\n\
               {-# BUILTIN %s from #-}\n"
              type_ type_ type_ type_ builtin
          in
          let modules = [ ("Own", definition) ] in
          accepts ~modules ~bare:true "import Own\nimport Own\n";
          rejects ~modules ~bare:true
            ("import Own\nimport Agda.Builtin." ^ converter ^ "\n")
            ("duplicate binding for builtin " ^ builtin
           ^ " through the import of Agda.Builtin." ^ converter))
        [ "Nat"; "String" ]);

  it "should give a renamed operator its own associativity and precedence"
    (fun () ->
      accepts
        {|
open import Agda.Builtin.Nat using (_-_)
module Arithmetic where
  infixr 5 _⊖_
  _⊖_ = _-_

open Arithmetic using (_⊖_)
open Arithmetic renaming (_⊖_ to infixl 8.5 _⊘_)

original : 9 ⊖ 4 ⊖ 2 ≡ 7
original = refl

renamed : 9 ⊘ 4 ⊘ 2 ≡ 3
renamed = refl

precedence : 12 ⊘ 7 + 1 ≡ 6
precedence = refl
|});
  it "should treat a fixity on a module rename as inert" (fun () ->
      accepts
        {|
module Package where
  module Inner where
    value : ℕ
    value = 7

open Package renaming (module Inner to infixr -0.5 Renamed)

renamed : Renamed.value ≡ 7
renamed = refl
|});

  it "should preserve independent parameters of a public import" (fun () ->
      let modules =
        [
          ( "Ambient",
            {|
open import Agda.Builtin.Nat renaming (Nat to ℕ)
module Ambient (n : ℕ) where

external-value : ℕ
external-value = n
|}
          );
        ]
      in
      accepts ~modules
        {|
module Public {a b : ℕ} where
  open import Ambient public
  own-value : ℕ
  own-value = a + b

module Concrete = Public {a = 2} {b = 3}

own-computes : Concrete.own-value ≡ 5
own-computes = refl

import-computes : Concrete.external-value 7 ≡ 7
import-computes = refl
|});

  it "should keep pending equations in the source that created them" (fun () ->
      let modules =
        [ ("Small", "module Small where\nseed : Set₁\nseed = Set\n") ]
      in
      rejects ~modules
        {|
data Choice : Set where first second third : Choice
Pick : Choice → Set
Pick first = ℕ
Pick second = Bool
Pick third = ℕ

data Shape (A : Set) (x : A) : Set where
  shape : Shape A x

import-here : Shape (Pick _) zero → Set₁
import-here _ = Small.seed
  where import Small
|}
        "unsolved metavariable");

  let two_modules =
    {|
module A where
  x : ℕ
  x = 0
  infixl 6 _⊕_
  _⊕_ : ℕ → ℕ → ℕ
  m ⊕ n = m
  data D : Set where
    c : D
module B where
  x : ℕ
  x = 1
  infixl 6 _⊕_
  _⊕_ : ℕ → ℕ → ℕ
  m ⊕ n = n
  c : ℕ
  c = 2
  data E : Set where
    d : E
|}
  in
  it "should export constructors with the same name together" (fun () ->
      let lib =
        ( "Choices",
          {|
module Choices where
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool)

data Left : Set where
  pack : ℕ → Left

data Right : Set where
  pack : Bool → Right
|}
        )
      in
      let modules = [ lib ] in
      accepts ~modules
        {|
open import Choices using (Left; Right; pack)

left : Left
left = pack 3

right : Right
right = pack true

amount : Left → ℕ
amount (pack n) = n

test : amount left ≡ 3
test = refl
|};
      accepts ~modules
        {|
import Choices as C renaming (pack to tagged)

left : C.Left
left = C.tagged 3

right : C.Right
right = C.tagged true
|});
  it "should preserve private constructors and openings" (fun () ->
      let lib =
        ( "Choices",
          {|
module Choices where
open import Agda.Builtin.Nat renaming (Nat to ℕ)

module Neighbors where
  data Neighbor : Set where
    pack : ℕ → Neighbor

module Exported where
  open Neighbors

  private
    data Hidden : Set where
      pack : ℕ → Hidden

  data Public : Set where
    pack : ℕ → Public

  HiddenAlias : Set
  HiddenAlias = Hidden

  NeighborAlias : Set
  NeighborAlias = Neighbor

  hidden-here : HiddenAlias
  hidden-here = pack 1

  neighbor-here : NeighborAlias
  neighbor-here = pack 2
|}
        )
      in
      let modules = [ lib ] in
      let imported = "import Choices as C\n" in
      accepts ~modules
        (imported ^ "good : C.Exported.Public\ngood = C.Exported.pack 3\n");
      rejects ~modules
        (imported ^ "bad : C.Exported.HiddenAlias\nbad = C.Exported.pack 3\n")
        "!=<";
      rejects ~modules
        (imported ^ "bad : C.Exported.NeighborAlias\nbad = C.Exported.pack 3\n")
        "!=<");
  it "should keep re-exported constructors beside newly declared ones"
    (fun () ->
      let lib =
        ( "Choices",
          {|
module Choices where
open import Agda.Builtin.Nat renaming (Nat to ℕ)

module First where
  data Left : Set where
    pack : ℕ → Left

module All where
  open First public
  data Right : Set where
    pack : ℕ → Right
|}
        )
      in
      accepts ~modules:[ lib ]
        {|
import Choices as C
left : C.All.Left
left = C.All.pack 2
right : C.All.Right
right = C.All.pack 3
|});
  let numbers =
    ( "Numbers",
      {|
module Numbers where

record Pointed : Set₁ where
  field
    Carrier : Set
    zero : Carrier
    point : Carrier

data Nat : Set where
  zero : Nat
  suc : Nat → Nat

data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc : ∀ {n} → Fin n → Fin (suc n)

module N where
  pattern none = Nat.zero
module F where
  pattern none = Fin.zero
|}
    )
  in
  it "should join constructors opened after a field of the same name" (fun () ->
      accepts ~modules:[ numbers ]
        {|
open import Numbers using (Pointed; Nat; Fin)

module _ (P : Pointed) where
  open Pointed P
  open Nat using (zero; suc)
  open Fin using (zero; suc)
  open Fin using (zero)
  open Pointed P using (zero)

  first : (n : Nat) → Fin (suc (suc n)) → Carrier
  first n zero = point
  first n (suc k) = point
|});
  it "should join pattern synonyms opened after a field of the same name"
    (fun () ->
      accepts ~modules:[ numbers ]
        {|
open import Numbers using (Pointed; Nat; Fin; module N; module F)

module _ (P : Pointed) where
  open Pointed P renaming (zero to none)
  open N using (none)
  open F using (none)

  first : (n : Nat) → Fin (Nat.suc n) → Carrier
  first n none = point
  first n (Fin.suc k) = point
|});
  it "should ensure that an import alone gives qualified names" (fun () ->
      accepts ~modules "import Lib\nc : Lib.Colour\nc = Lib.red\n";
      rejects ~modules "import Lib\nc : Colour\nc = red\n"
        "not in scope: Colour";
      accepts ~modules "import Lib as L\nc : L.Colour\nc = L.Inner.favourite\n";
      rejects ~modules "import Lib as L\nc : Lib.Colour\nc = Lib.red\n"
        "not in scope");

  it "should reject a new module that hides a visible module" (fun () ->
      let modules =
        [
          ( "Library",
            {|module Library where
module M (A : Set) where
  T : Set
  T = A
module N where
  t : Set₁
  t = Set
private
  module P where
value : Set₁
value = Set
|}
          );
        ]
      in
      let accept = accepts ~modules in
      let reject text name =
        rejects ~modules text ("duplicate definition of module " ^ name)
      in
      let opened = "open import Library\n" in
      List.iter
        (fun body -> reject (opened ^ body ^ "\n") "M")
        [
          "module M {A : Set} (B : Set) where";
          "private\n  module M where";
          "module Child where\n  module M where";
          "module M = N";
          "open module M = N";
          "module M (A : Set) = N";
          "data M : Set where";
          "record M : Set where";
        ];
      reject "import Library as M\nmodule M where\n" "M";
      reject "open import Library renaming (module M to R)\nmodule R where\n"
        "R";
      reject "module M where\nmodule M where\n" "M";
      reject "data M : Set where\nmodule M where\n" "M";
      reject "record M : Set where\nmodule M where\n" "M";
      reject "data M : Set\nmodule M where\ndata M where\n" "M";
      rejects "module A.M where\n" "local modules cannot have qualified names";
      accept (opened ^ "open Library\nopen N\nopen N\nmodule S = N\n");
      accept (opened ^ "module P where\nmodule value where\n");
      accept "import Library\nmodule M where\n";
      accept
        "open import Library hiding (module M)\n\
         module M (A : Set) = Library.M A\n";
      accept
        "open import Library renaming (module M to Z)\n\
         module M (A : Set) = Z A\n";
      accept "module M where\n  module M where\n";
      accept "module M where\nopen import Library\n");
  it "should keep the identity of a primitive or filtered module" (fun () ->
      let modules = [ ("Other", "module Other where\nmodule M where\n") ] in
      List.iter
        (fun options ->
          let source body = "module test where\n" ^ body in
          let accept text =
            accepts ~modules ~bare:true ~options (source text)
          in
          let reject text message =
            rejects ~modules ~bare:true ~options (source text) message
          in
          List.iter
            (fun declaration ->
              reject
                (declaration ^ "\nmodule L where\n")
                "duplicate definition of module L")
            [
              "import Agda.Primitive as L";
              "open import Agda.Primitive as L";
              "import Agda.Primitive as L using ()";
              "import Other as L using ()";
              "import Other as L using (module M)";
            ];
          accept "import Agda.Primitive as L\nopen L\nmodule Agda where\n";
          accept
            "import Agda.Primitive as L using ()\n\
             import Agda.Primitive as L using (Level)\n\
             open L\n";
          accept "import Other as L using ()\nmodule Fresh = L\n";
          reject
            "import Agda.Primitive as L using (Level)\n\
             import Other as L using (module M)\n\
             open L\n"
            "ambiguous module name L")
        [ ""; "{-# OPTIONS --no-import-sorts #-}\n" ]);
  it "should keep a qualified import alongside a newly named prefix" (fun () ->
      let modules =
        [ ("Pkg.File", "module Pkg.File where\nmodule M where\n") ]
      in
      let prefix = "import Pkg.File\n" in
      let use = "module Surface = Pkg.File\n" in
      accepts ~modules (prefix ^ "module Pkg where\n" ^ use);
      accepts ~modules (prefix ^ "module Pkg = Pkg.File.M\n" ^ use);
      rejects ~modules
        (prefix ^ "module Pkg where\nopen Pkg\nmodule Surface = File\n")
        "no module File in scope");
  it "should retain independent child imports when opening their parent"
    (fun () ->
      let modules =
        [
          ( "Ns.Parent",
            "module Ns.Parent where\ndata Shade : Set where light : Shade\n" );
          ( "Ns.Parent.Child",
            "module Ns.Parent.Child where\ndata Hue : Set where red : Hue\n" );
        ]
      in
      let imports = "import Ns.Parent.Child\nopen import Ns.Parent\n" in
      rejects ~modules "import Ns.Parent.Child\nmodule Alias = Ns.Parent\n"
        "no module Ns.Parent in scope";
      accepts ~modules
        (imports
       ^ {|
module ChildAlias = Ns.Parent.Child
x : Shade
x = light
y : ChildAlias.Hue
y = Ns.Parent.Child.red
|}
        );
      rejects ~modules
        (imports ^ "module ChildAlias = Child\n")
        "no module Child in scope";
      rejects ~modules
        (imports ^ "module Copy = Ns.Parent\nmodule ChildAlias = Copy.Child\n")
        "no module Copy.Child in scope");
  it "should distinguish an imported file from a nested module of the same name"
    (fun () ->
      let modules =
        [
          ( "Ns.Parent",
            "module Ns.Parent where\n\
             module Child where\n\
            \  data Other : Set where still : Other\n" );
          ( "Ns.Parent.Child",
            "module Ns.Parent.Child where\ndata Hue : Set where red : Hue\n" );
        ]
      in
      List.iter
        (fun imports ->
          rejects ~modules
            (imports ^ "module Alias = Ns.Parent.Child\n")
            "ambiguous module name Ns.Parent.Child";
          accepts ~modules
            (imports
           ^ "module Copy = Ns.Parent\n\
              x : Copy.Child.Other\n\
              x = Copy.Child.still\n"))
        [
          "import Ns.Parent.Child\nopen import Ns.Parent\n";
          "open import Ns.Parent\nimport Ns.Parent.Child\n";
        ]);
  it "should share the qualified view with a later filtered import" (fun () ->
      let opening = "open import Lib using (red)\n" in
      let filtered = opening ^ "import Lib as L using (green)\n" in
      accepts ~modules
        (filtered
       ^ {|
c : L.Colour
c = L.blue
computed : L.red L.then c ≡ L.blue
computed = refl
|}
        );
      accepts ~modules
        (opening ^ "import Lib as L hiding (blue)\nc : L.Colour\nc = L.blue\n");
      rejects ~modules
        (filtered ^ "c : L.Colour\nc = green\n")
        "not in scope: green";
      rejects ~modules
        (filtered ^ "c : L.Colour\nc = L.secret\n")
        "not in scope: L.secret");
  it "should join a new alias with a different file under the same name"
    (fun () ->
      let other =
        ("Other", "module Other where\nvalue : Set₁\nvalue = Set\n")
      in
      accepts ~modules:(other :: modules)
        {|
open import Lib using (red)
import Other as L
import Lib as L using (green)
c : L.Colour
c = L.blue
t : Set₁
t = L.value
|});
  it "should share only the union of plain import selections" (fun () ->
      let imports =
        "import Lib as A using (red)\nimport Lib as B using (Colour)\n"
      in
      accepts ~modules (imports ^ "c : A.Colour\nc = B.red\n");
      rejects ~modules
        (imports ^ "c : A.Colour\nc = B.blue\n")
        "not in scope: B.blue");
  it "should retain conflicting qualified renamings across imports" (fun () ->
      let modules =
        [
          ( "Names",
            "module Names where\n\
             open import Agda.Builtin.Nat\n\
             x z : Nat\n\
             x = 1\n\
             z = 3\n" );
        ]
      in
      let imports =
        {|
open import Names using ()
import Names as L using () renaming (x to z)
import Names as B using (x)
|}
      in
      List.iter
        (fun name ->
          rejects ~modules (imports ^ "bad = " ^ name ^ "\n") "ambiguous name")
        [ "Names.z"; "L.z"; "B.z" ]);
  it "should refresh earlier qualified aliases from the same opened file"
    (fun () ->
      accepts ~modules
        {|
import Lib as L using (red)
import Lib as Other hiding (blue)
open import Lib using (red) renaming (Colour to C)

pattern next = L.blue

choose : C → C
choose next = Other.blue
choose c = c

computes : choose L.blue ≡ L.blue
computes = refl
|});
  it "should keep the opening filter for unqualified names" (fun () ->
      rejects ~modules "import Lib as L using (red)\nc : L.Colour\nc = L.blue\n"
        "not in scope";
      rejects ~modules
        {|
import Lib as L using (red)
open import Lib using ()
c : L.Colour
c = blue
|}
        "not in scope: blue");
  it "should replace old qualified renamings with the exported spelling"
    (fun () ->
      let imports =
        "import Lib as L renaming (blue to azure)\nopen import Lib using ()\n"
      in
      accepts ~modules (imports ^ "c : L.Colour\nc = L.blue\n");
      rejects ~modules (imports ^ "c : L.Colour\nc = L.azure\n") "not in scope");
  it "should keep private names out of refreshed qualified aliases" (fun () ->
      rejects ~modules
        {|
import Lib as L using (red)
open import Lib using ()
c : L.Colour
c = L.secret
|}
        "not in scope");
  it "should keep a different file's alias filtered" (fun () ->
      let other =
        ("Other", "module Other where\nvalue : Set₁\nvalue = Set\n")
      in
      rejects ~modules:(other :: modules)
        {|
import Other as O using ()
open import Lib using ()
c : Set₁
c = O.value
|}
        "not in scope");
  it "should keep a module-local alias in its lexical scope" (fun () ->
      let inside =
        {|
module Inner where
  import Lib as L using (Colour; red)
  c : L.Colour
  c = L.red
open import Lib using ()
|}
      in
      accepts ~modules (inside ^ "c : Lib.Colour\nc = Inner.c\n");
      rejects ~modules (inside ^ "c : Lib.Colour\nc = L.red\n") "not in scope");

  it "should ensure that opening brings names and fixities into scope"
    (fun () ->
      accepts ~modules
        {|
open import Lib
c : Colour
c = red then green then blue
same : c ≡ green
same = refl
d : Colour
d = Inner.favourite
|});
  it "should ensure that using, hiding, and renaming filter the names"
    (fun () ->
      accepts ~modules
        "open import Lib using (Colour; red)\nc : Colour\nc = red\n";
      rejects ~modules
        "open import Lib using (Colour; red)\nc : Colour\nc = green\n"
        "not in scope: green";
      accepts ~modules "open import Lib hiding (red)\nc : Colour\nc = green\n";
      rejects ~modules "open import Lib hiding (red)\nc : Colour\nc = red\n"
        "not in scope: red";
      accepts ~modules
        "open import Lib renaming (red to rouge)\n\
         c : Colour\n\
         c = rouge then green\n";
      rejects ~modules
        "open import Lib renaming (red to rouge)\nc : Colour\nc = red\n"
        "not in scope: red";
      accepts ~modules
        "open import Lib using (Colour) renaming (blue to bleu)\n\
         c : Colour\n\
         c = bleu\n";
      accepts ~modules
        "open import Lib using (module Inner)\n\
         open Inner\n\
         c : Lib.Colour\n\
         c = favourite\n");
  it "should ensure that hiding a name hides its module too" (fun () ->
      let record =
        ( "Rec",
          "module Rec where\n\
           open import Agda.Builtin.Nat renaming (Nat to ℕ)\n\
           record R : Set where\n\
          \  field\n\
          \    n : ℕ\n" )
      in
      let modules = [ record ] in
      (* The module alone can be hidden; the name stays. *)
      accepts ~modules "open import Rec hiding (module R)\nx : Set\nx = R\n";
      rejects ~modules "open import Rec hiding (module R)\nx : R → ℕ\nx = R.n\n"
        "not in scope: R.n";
      (* Hiding the name hides both. *)
      rejects ~modules "open import Rec hiding (R)\nx : Set\nx = R\n"
        "not in scope: R";
      rejects ~modules "open import Rec hiding (R)\nx : Rec.R → ℕ\nx = R.n\n"
        "not in scope: R.n");
  it "should drop what a directive names but the module does not export"
    (fun () ->
      (* Agda only warns with ModuleDoesntExport and drops the name. *)
      let warnings body =
        let source = Source.of_string ("module M where\n" ^ body) in
        match Check.run ~path:"M.agda" source with
        | Ok checked ->
            Ok
              (List.map
                 (fun (diagnostic : Check.diagnostic) ->
                   List.hd (String.split_on_char ' ' diagnostic.message))
                 (Check.warnings checked))
        | Error diagnostic -> Error diagnostic.message
      in
      assert_eq ~expected:(Ok [ "[ModuleDoesntExport]" ])
        (warnings
           "open import Agda.Builtin.Nat using (Nat; missing)\nn : Nat\nn = 0\n");
      rejects ~modules
        "open import Lib using (purple)\nc : Lib.Colour\nc = red\n"
        "not in scope: red";
      accepts ~modules "open import Lib hiding (purple)\nc : Colour\nc = red\n";
      rejects ~modules
        "open import Lib renaming (purple to violet)\nc : Colour\nc = violet\n"
        "not in scope: violet";
      accepts ~modules "open import Lib using (module Outer; Colour)\n";
      (* Private names are not exported. *)
      rejects ~modules
        "open import Lib using (secret)\nc : Lib.Colour\nc = secret\n"
        "not in scope: secret";
      rejects ~modules "open import Lib\nc : Colour\nc = secret\n"
        "not in scope: secret");
  it "should distinguish repeated modules in using and hiding" (fun () ->
      let package =
        "module M where\n  y = 2\n  module Inner where\n    n = 1\n"
      in
      accepts
        (package ^ "open M using (module Inner; module Inner)\n"
       ^ "proof : Inner.n ≡ 1\nproof = refl\n");
      rejects
        (package ^ "open M hiding (y; module Inner; y; module Inner)\n")
        "repeated names in import directive: module Inner, y");
  it "should reject a name mentioned twice in a directive" (fun () ->
      let repeated = "repeated name in import directive: red" in
      rejects ~modules "open import Lib hiding (red) using (red)\n" repeated;
      rejects ~modules "open import Lib hiding (red) renaming (red to rouge)\n"
        repeated;
      rejects ~modules "open import Lib hiding (red; red)\n" repeated;
      rejects ~modules "open import Lib renaming (red to a; red to b)\n"
        repeated;
      rejects ~modules "open import Lib using (red) renaming (red to rouge)\n"
        repeated;
      rejects ~modules
        "open import Lib hiding (red; green) using (red; green)\n"
        "repeated names in import directive: green, red";
      (* A name is repeated even if the module does not export it. *)
      rejects ~modules
        "open import Lib using (purple) renaming (purple to violet)\n"
        "repeated name in import directive: purple";
      (* Repeats within [using] are dropped, and a module is another name. *)
      accepts ~modules
        "open import Lib using (Colour; red; red)\nc : Colour\nc = red\n";
      accepts ~modules
        "open import Lib using (Colour; module Inner) renaming (red to Inner)\n\
         c : Colour\n\
         c = Inner\n");
  it "should reject a directive that brings a name in twice" (fun () ->
      rejects ~modules "open import Lib using (red) renaming (green to red)\n"
        "ambiguous imports from the directive for red";
      rejects ~modules
        "open import Lib renaming (red to rouge; green to rouge)\n"
        "ambiguous imports from the directive for rouge";
      rejects ~modules
        "open import Lib renaming (module Inner to I; red to I; green to I)\n"
        "ambiguous imports from the directive for I";
      accepts ~modules
        "open import Lib renaming (module Inner to I; red to I)\n\
         c : Colour\n\
         c = I\n");
  it "should make a name that a renaming clashes with ambiguous" (fun () ->
      (* Agda only warns about the clash; a use of the name is an error. *)
      accepts ~modules "open import Lib renaming (red to green)\n";
      rejects ~modules
        "open import Lib renaming (red to Colour)\nc : Lib.Colour\nc = Colour\n"
        "ambiguous name";
      accepts ~modules
        "open import Lib renaming (red to red)\nc : Colour\nc = red\n";
      accepts ~modules
        "open import Lib using (Colour) renaming (red to green)\n\
         c : Colour\n\
         c = green\n";
      (* A module renamed onto a kept one stands beside it: its qualified
         names are found in both, and opening the name is ambiguous. *)
      let clash =
        ( "Clash",
          "module Clash where\n\
           module N where\n\
          \  x : Set₁\n\
          \  x = Set\n\
           module K where\n\
          \  y : Set₁\n\
          \  y = Set\n" )
      in
      let opened = "open import Clash renaming (module K to N)\n" in
      accepts ~modules:[ clash ]
        (opened ^ "z : Set₁\nz = N.y\nw : Set₁\nw = N.x\n");
      rejects ~modules:[ clash ] (opened ^ "open N\n") "ambiguous module name N";
      rejects ~modules:[ clash ]
        (opened ^ "module M = N\n")
        "ambiguous module name N");
  it "should ensure that two modules opened under one name are ambiguous"
    (fun () ->
      (* Pinned Agda 2.8.0 reports AmbiguousModule for each rejection and
         checks each accepted case. *)
      let n_in name body =
        Printf.sprintf "module %s where\n  module N where\n    %s\n" name body
      in
      let two = n_in "A" "postulate x : Set" ^ n_in "B" "postulate y : Set" in
      rejects (two ^ "open A\nopen B\nopen N\n") "ambiguous module name N";
      (* A qualified name is still looked up in both. *)
      accepts (two ^ "open A\nopen B\nz : Set\nz = N.x\nw : Set\nw = N.y\n");
      (* So is the target of an alias. *)
      rejects (two ^ "open A\nopen B\nmodule C = N\n") "ambiguous module name N";
      (* One module reached twice, or through a re-export, is one module. *)
      let one = n_in "A" "postulate x : Set" in
      accepts (one ^ "open A\nopen A\nopen N\nz : Set\nz = x\n");
      accepts (one ^ "module B where\n  open A public\nopen A\nopen B\nopen N\n");
      (* An alias or an application is a copy: a module of its own. *)
      rejects
        (one ^ "module B = A\nopen A\nopen B\nopen N\n")
        "ambiguous module name N";
      rejects
        "module A (X : Set₁) where\n\
        \  module N where\n\
        \    y : Set₁\n\
        \    y = X\n\
         open A Set\n\
         open A Set\n\
         open N\n"
        "ambiguous module name N");
  it "should ensure that public openings are exported again" (fun () ->
      let reexport =
        ( "Again",
          "module Again where\nopen import Lib using (Colour; red) public\n" )
      in
      let quiet =
        ("Quiet", "module Quiet where\nopen import Lib using (Colour; red)\n")
      in
      accepts ~modules:[ lib; reexport ]
        "open import Again\nc : Colour\nc = red\n";
      rejects ~modules:[ lib; quiet ] "open import Quiet\nc : Colour\nc = red\n"
        "not in scope: Colour");
  it "should ensure that a name takes the module of its name along" (fun () ->
      let lib =
        ( "Rec",
          {|module Rec where
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)
record R : Set where
  field
    n : ℕ
module Only where
  x : ℕ
  x = 1
|}
        )
      in
      let modules = [ lib ] in
      accepts ~modules "open import Rec using (R)\nf : R → ℕ\nf r = R.n r\n";
      accepts ~modules
        "open import Rec renaming (R to S)\nf : S → ℕ\nf r = S.n r\n";
      accepts ~modules
        "open import Rec using () renaming (R to S)\nf : S → ℕ\nf r = S.n r\n";
      (* Under its old name the module is gone. *)
      rejects ~modules
        "open import Rec renaming (R to S)\nf : S → ℕ\nf r = R.n r\n"
        "not in scope: R.n";
      (* [module R] is the module without the name, *)
      rejects ~modules
        "open import Rec using (module R)\ng : R\ng = record { n = 1 }\n"
        "not in scope: R";
      (* and a module is not a name. *)
      rejects ~modules "open import Rec using (Only)\ny : ℕ\ny = Only.x\n"
        "not in scope: Only.x";
      (* [hiding (module R)] leaves the name without its module, so an alias
         of the same name is the only module [R]. *)
      accepts ~modules
        "open import Rec as R using (R) hiding (module R)\n\
         y : ℕ\n\
         y = R.Only.x\n";
      rejects ~modules
        "open import Rec using (R) hiding (module R)\nf : R → ℕ\nf r = R.n r\n"
        "not in scope: R.n");
  it "should ensure that a name brought twice is ambiguous where it is used"
    (fun () ->
      let both = two_modules ^ "open A\nopen B\n" in
      (* Opening both is no error: a name keeps its module, and what only one
     of them has is not touched. *)
      accepts (both ^ "g : A.x ≡ 0\ng = refl\nh : E\nh = d\n");
      rejects (both ^ "y : ℕ\ny = x\n") "ambiguous name: it could be";
      rejects (both ^ "y : ℕ\ny = 1 ⊕ 2\n") "ambiguous name";
      rejects (both ^ "k : ℕ\nk = c\n") "ambiguous name";
      (* A binder of that name is a variable as ever, *)
      accepts
        (both
       ^ {|
f : ℕ → ℕ
f x = x
g : ℕ → ℕ
g = λ x → x
h : ℕ
h = let x = 3 in x
i : (x : ℕ) → x ≡ x
i x = refl
|}
        );
      (* and in a pattern the name is the constructor, if one of them is. *)
      accepts (both ^ "f : D → ℕ\nf c = 0\n");
      (* The same thing reached twice is itself, and hiding one of two leaves
     the other. *)
      accepts
        (two_modules
       ^ {|
open A
open A
open B hiding (x; _⊕_; c)
y : x ⊕ x ≡ 0
y = refl
z : D
z = c
|}
        );
      (* A name is ambiguous only where both are open, *)
      rejects
        (two_modules
       ^ "open A\nmodule Inner where\n  open B\n  y : ℕ\n  y = x\n")
        "ambiguous name";
      accepts
        (two_modules
       ^ "open A\nmodule Inner where\n  open B\nz : x ≡ 0\nz = refl\n");
      (* and also against a definition that was there before. *)
      rejects
        (two_modules ^ "x : ℕ\nx = 5\nopen A using (x)\ny : ℕ\ny = x\n")
        "ambiguous name");
  it "should ensure that a public opening exports a name once" (fun () ->
      rejects
        (two_modules ^ "module C where\n  open A public\n  open B public\n")
        "duplicate definition of";
      rejects
        (two_modules ^ "module C where\n  x : ℕ\n  x = 1\n  open A public\n")
        "duplicate definition of x: the module already exports that name";
      (* The same thing may be exported twice, constructors share a name, and a
     private name is not exported. *)
      accepts
        (two_modules
       ^ {|
module C where
  open A public
  open A public
  open B public using (E; d)
open C
y : x ≡ 0
y = refl
module Shared where
  data F : Set where
    c : F
module G where
  open A public using (D; c)
  open Shared public
open G
k : F
k = c
|}
        );
      accepts
        (two_modules
       ^ {|
module H where
  private
    x : ℕ
    x = 1
  open A public using (x)
z : H.x ≡ 0
z = refl
|}
        );
      (* Fields share a name too, and so does what an opened record makes of
     them; a definition of a record's module does not. *)
      let record =
        "record P : Set where\n  field\n    a : ℕ\n  b : ℕ\n  b = suc a\n"
      in
      let q body =
        record ^ "record Q : Set where\n  field\n    p : P\n    q : P\n" ^ body
      in
      accepts (q "  open P p public\n  open P q public using (a)\n");
      accepts
        (record
       ^ "record Q : Set where\n\
         \  field\n\
         \    p : P\n\
         \    a : ℕ\n\
         \  open P p public\n");
      rejects
        (q "  open P p public\n  open P q public using (b)\n")
        "duplicate definition of b";
      rejects
        (q "  open P p\n  open P q\n  r : ℕ\n  r = b\n")
        "ambiguous name: more than one opening brings it");
  it "should re-export all overloaded projections across public openings"
    (fun () ->
      let records =
        {|
module A where
  record R : Set where
    field get : ℕ
  open R public
module B where
  record S : Set where
    field get : Bool
  open S public
module C where
  record T : Set where
    field get : ℕ
  open T public
|}
      in
      let uses =
        {|
first : D.R → ℕ
first r = D.get r
second : D.S → Bool
second s = D.get s
third : D.T → ℕ
third t = D.get t
|}
      in
      accepts
        (records
       ^ "module D where\n  open A public\n  open B public\n  open C public\n"
       ^ uses);
      accepts
        (records
       ^ {|
module All where
  open B public
  open C public
module D where
  open A public
  open All public
  open A public
|}
       ^ uses);
      rejects
        (records
       ^ {|
module N where
  get : ℕ
  get = 0
module D where
  open A public
  open B public
  open N public
|}
        )
        "duplicate definition of get");
  it "should ensure that modules of one name are looked up together" (fun () ->
      let named =
        ( "Named",
          {|module Named where
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)
data R : Set where
  mk : R
val : ℕ
val = 1
module Inner where
  deep : ℕ
  deep = 2
|}
        )
      in
      let other =
        ( "Other",
          {|module Other where
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)
val : ℕ
val = 5
only : ℕ
only = 7
|}
        )
      in
      (* A file imported under the name of a datatype it declares: the name
     reaches into the file and into the datatype's own module. *)
      accepts ~modules:[ named ]
        {|
open import Named as R hiding (val)
a : R.val ≡ 1
a = refl
b : R
b = R.mk
c : R.Inner.deep ≡ 2
c = refl
|};
      (* Two files under one name: what only one of them has is found, *)
      accepts ~modules:[ named; other ]
        "import Named as M\n\
         import Other as M\n\
         a : ℕ\n\
         a = M.only\n\
         c : M.R\n\
         c = M.mk\n";
      (* what both have is not. *)
      rejects ~modules:[ named; other ]
        "import Named as M\nimport Other as M\nb : ℕ\nb = M.val\n"
        "not in scope: M.val";
      (* The same file twice is one module. *)
      accepts ~modules:[ named ]
        "import Named as M\nimport Named as M\na : ℕ\na = M.val\n");
  it "should ensure that modules are found, checked once, and acyclic"
    (fun () ->
      rejects "open import Nowhere\n" "module not found: Nowhere";
      rejects
        ~modules:
          [
            ("A", "module A where\nopen import B\n");
            ("B", "module B where\nopen import A\n");
          ]
        "open import A\n" "cyclic module dependency";
      (* An error in an imported module is an error of the import. *)
      rejects
        ~modules:[ ("Broken", "module Broken where\nx : Set\nx = Set\n") ]
        "open import Broken\n" "!=<";
      (* A module reached twice is the same module. *)
      accepts
        ~modules:
          [
            lib;
            ("Left", "module Left where\nopen import Lib public\n");
            ("Right", "module Right where\nopen import Lib public\n");
          ]
        "open import Left\nopen import Right\nc : Colour\nc = red\n")
