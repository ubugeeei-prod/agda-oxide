let accepts, rejects = Source_cases.(accepts, rejects)

(* An instance argument that a record of a number provides. *)
let witness =
  {|
record Witness (n : ℕ) : Set where
  field
    amount : ℕ

value : (n : ℕ) → {{Witness n}} → ℕ
value n {{proof}} = Witness.amount proof

use : (n : ℕ) → {{Witness n}} → ℕ → ℕ
use n {{proof}} m = Witness.amount proof + m
|}

let successor =
  {|
instance
  next : {n : ℕ} → Witness (suc n)
  next {n} = record { amount = n }
|}

let register it =
  it "should expose a non-eta receiver's instance fields only in its module"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let record directive =
        "open import Agda.Builtin.Equality using (_≡_; refl)\n\
         data B : Set where\n\
        \  yes : B\n\
         get : {{x : B}} → B\n\
         get {{x}} = x\n\
         record R : Set where\n" ^ directive
        ^ "  field {{p}} : B\n\
          \  method : B\n\
          \  method = get\n\
           proof : (r : R) → R.method r ≡ R.p r\n\
           proof r = refl\n"
      in
      let own = record "  no-eta-equality\n" in
      let nested =
        "record S : Set where\n\
        \  no-eta-equality\n\
        \  field r : R\n\
        \  nested : B\n\
        \  nested = get\n"
      in
      accepts ~bare:true ~options own;
      accepts ~bare:true ~options (record "" ^ nested);
      let reject suffix =
        rejects ~bare:true ~options (own ^ suffix) "No instance of type B"
      in
      reject nested;
      reject "outside : R → B\noutside r = get\n");
  it "should remove the unnamed instance consumed by a constructor pattern"
    (fun () ->
      let source =
        {|module test where
data Fuel : Set where
  end : Fuel
  more : {{Fuel}} → Fuel
get : {{fl : Fuel}} → Fuel
get {{fl}} = fl
step : {{fl : Fuel}} → Fuel
|}
      in
      let step ending =
        source ^ "step {{end}} = end\nstep {{" ^ ending ^ "}} = get\n"
      in
      accepts ~bare:true (step "more");
      accepts ~bare:true (source ^ "step {{f}} = get\n");
      rejects ~bare:true
        (source ^ "step {{end}} = get\nstep {{more}} = end\n")
        "No instance of type Fuel";
      rejects ~bare:true (step "cue@more") "Resolve instance argument");
  it "should scope anonymous instances by the module that declares them"
    (fun () ->
      let values =
        {|
record Pick : Set where
  field pick : ℕ
open Pick {{...}}
zeroPick onePick : Pick
zeroPick = record { pick = 0 }
onePick = record { pick = 1 }
|}
      in
      let first =
        {|
module _ where
  instance _ = zeroPick
  module Child where
    value : ℕ
    value = pick
  first : ℕ
  first = Child.value
|}
      in
      let siblings =
        values ^ first
        ^ {|
module _ where
  instance _ = onePick
  second : ℕ
  second = pick
checkFirst : first ≡ 0
checkFirst = refl
checkSecond : second ≡ 1
checkSecond = refl
|}
      in
      accepts siblings;
      accepts ~options:"{-# OPTIONS --no-qualified-instances #-}\n" siblings;
      rejects
        (values ^ first ^ "outside : ℕ\noutside = pick\n")
        "No instance of type Pick";
      rejects
        (values
       ^ {|
instance _ = zeroPick
module Child where
  instance _ = onePick
  ambiguous : ℕ
  ambiguous = pick
|}
        )
        "Failed to solve the following constraints");
  it "should use registered definitions or eligible local arguments" (fun () ->
      rejects
        (witness
       ^ {|
ordinary : Witness 0
ordinary = record { amount = 7 }
bad : ℕ
bad = value 0
|}
        )
        "No instance of type";
      accepts
        (witness
       ^ {|
relay : (n : ℕ) → {{p : Witness n}} → ℕ
relay n = value n
test : relay 0 {{record { amount = 7 }}} ≡ 7
test = refl
|}
        );
      rejects
        (witness
       ^ {|
relay : (n : ℕ) → .{{p : Witness n}} → ℕ
relay n = value n
|})
        "No instance of type");
  it "should follow the lexical visibility of qualified candidates" (fun () ->
      let lib =
        ( "Choices",
          "open import Agda.Builtin.Nat renaming (Nat to ℕ)\n\
           module Choices where\n" ^ witness ^ successor
          ^ {|
private
  instance
    secret : Witness 0
    secret = record { amount = 7 }
|}
        )
      in
      let modules = [ lib ] in
      accepts ~modules
        "import Choices as C renaming (next to successor)\n\
         test : C.value 3 ≡ 2\n\
         test = refl\n";
      rejects ~modules
        "import Choices as C hiding (next)\ntest : ℕ\ntest = C.value 3\n"
        "No instance of type";
      rejects ~modules "import Choices as C\ntest : ℕ\ntest = C.value 0\n"
        "No instance of type";
      (* A hidden candidate can become visible under a later alias. *)
      accepts ~modules
        {|
import Choices as C hiding (next)
first : {{p : C.Witness 3}} → ℕ
first = C.value 3
import Choices as D renaming (next to successor)
second : C.value 3 ≡ 2
second = refl
|};
      (* Leaving the section removes its implicit prefix. A new variable
         in the same slot must not supply the old parameter. *)
      let section =
        {|
import Choices as C hiding (next)
module M (p : C.Witness 3) where
  module Inner where
    instance
      item : C.Witness 3
      item = p
  good : ℕ
  good = C.value 3
|}
      in
      accepts ~modules section;
      rejects ~modules
        (section ^ "bad : C.Witness 3 → ℕ\nbad p = C.value 3\n")
        "No instance of type")
