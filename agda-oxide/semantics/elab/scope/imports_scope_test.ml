let accepts, rejects = Source_cases.(accepts, rejects)

let register ~modules it =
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
|})
