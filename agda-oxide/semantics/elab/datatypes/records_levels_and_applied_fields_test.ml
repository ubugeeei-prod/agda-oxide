let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should retain a local copattern when an open exports a namesake"
    (fun () ->
      let source =
        {|
record R : Set where
  constructor mk
  field second : ℕ
record S : Set where
  no-eta-equality
  field
    first : ℕ
    second : ℕ
  value : R
  value = mk 2
  open R value public|}
      in
      let read = "\nread : S → ℕ\nread a = S.second a\n" in
      accepts (source ^ {|
make : S
make .S.first = 0
make .S.second = 1
|});
      rejects (source ^ read) "several matching candidates";
      accepts (source ^ " hiding (second)" ^ read);
      accepts (source ^ " renaming (second to other)" ^ read));
  it "should check a projected field level in a Setω record" (fun () ->
      let source sort =
        Printf.sprintf
          {|
import Agda.Primitive as P
record Bound : Set where
  field level : P.Level
record Pack : %s where
  field
    bound : Bound
    carrier : Set (Bound.level bound)
    inhabitant : carrier
unpack : (p : Pack) → Pack.carrier p
unpack p = Pack.inhabitant p
|}
          sort
      in
      accepts (source "P.Setω");
      rejects (source "Set₁")
        "a field's universe cannot depend on earlier fields");
  it "should infer the universe of a relation using a hidden level field"
    (fun () ->
      accepts
        {|
import Agda.Primitive as P
Rel : ∀ {a} → Set a → (ℓ : P.Level) → Set (a P.⊔ P.lsuc ℓ)
Rel A ℓ = A → A → Set ℓ
record Relation {a} (A : Set a) : P.Setω where
  field
    {level} : P.Level
    _≈_ : Rel A level
|});
  it "should reject strict and higher universes in a Setω record" (fun () ->
      let source sort field =
        Printf.sprintf
          {|
import Agda.Primitive as P
record Pack : %s where
  field
    level : P.Level
    carrier : Set level
    extra : %s
|}
          sort field
      in
      let reason = "a field does not fit in the universe of its record" in
      accepts (source "P.Setω₁" "P.Setω");
      rejects (source "P.Setω" "P.Setω") reason;
      rejects ~options:"{-# OPTIONS --two-level #-}\n"
        (source "P.Setω" "P.SSet level")
        reason);
  it "should check only erased field types at compile time without K" (fun () ->
      let options = "{-# OPTIONS --erasure --without-K #-}\n" in
      let header =
        "record R (@0 A : Set) : Set where\n  constructor mk\n  field\n"
      in
      let erased = header ^ "    @0 fieldA : A\n" in
      let get = "get : {A : Set} → R A → A\nget = R.fieldA\n" in
      accepts ~options (erased ^ "@0 " ^ get);
      rejects ~options (erased ^ get) "[DefinitionIsErased]";
      rejects ~options (header ^ "    fieldA : A\n") "[VariableIsErased]";
      rejects ~options (erased ^ "    second : A\n") "[VariableIsErased]";
      rejects ~options (header ^ "    @0 fieldA : Set\n") "a field does not fit");
  it "should use an erased level in the record sort only at compile time"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let levels = "open import Agda.Primitive using (Level)\n" in
      let explicit =
        levels
        ^ "record R (@0 ℓ : Level) (A : Set ℓ) : Set ℓ where\n  field x : A\n"
      in
      accepts ~options explicit;
      accepts ~options:"{-# OPTIONS --erasure --without-K #-}\n" explicit;
      accepts ~options
        (levels
       ^ "variable\n\
         \  @0 ℓ : Level\n\
          record R (A : Set ℓ) : Set ℓ where\n\
         \  field x : A\n");
      rejects ~options
        (explicit ^ "  leak : Level\n  leak = ℓ\n")
        "Variable ℓ is declared erased";
      rejects ~options
        (levels ^ "record R (@0 ℓ : Level) : Set ℓ where\n  field x : Set ℓ\n")
        "a field does not fit");
  it "should keep instance parameters in the record module and its constructor"
    (fun () ->
      let source =
        {|
record C (A : Set) : Set where
  field get : A
open C {{...}}
record R (A : Set) {{c : C A}} : Set where
  constructor make
  field n : A
  value : A
  value = get
postulate
  c : C ℕ
  r : R ℕ {{c}}
|}
      in
      accepts
        (source
       ^ {|
x : ℕ
x = R.value {ℕ} {{c}} r
y : ℕ
y = R.n {ℕ} {{c}} r
z : R ℕ {{c}}
z = make {ℕ} {{c}} 1
fromType : R ℕ {{c}}
fromType = make 1
instance
  inst : C ℕ
  inst = c
inferred = make {ℕ} 1
|}
        );
      rejects
        (source ^ "bad : ℕ\nbad = R.value {ℕ} {c} r\n")
        "unexpected hidden argument";
      rejects
        (source ^ "bad : R ℕ {{c}}\nbad = make {ℕ} {c} 1\n")
        "unexpected hidden argument";
      rejects (source ^ "bad = make {ℕ} 1\n") "No instance of type C");
  it "should erase fields declared with @0" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let record =
        "record R : Set where\n  constructor mk\n  field @0 x : ℕ\n"
      in
      accepts ~options (record ^ "make : (@0 n : ℕ) → R\nmake n = mk n\n");
      rejects ~options
        (record ^ "f : R → ℕ\nf (mk y) = y\n")
        "[VariableIsErased]";
      rejects ~options
        (record ^ "f : R → ℕ\nf r = R.x r\n")
        "[DefinitionIsErased]";
      rejects ~options
        (record ^ "open R\n\nf : R → ℕ\nf r = r .x\n")
        "[DefinitionIsErased]");
  it "should check wide record assignments in declaration order" (fun () ->
      let names = List.init 40 (Printf.sprintf "f%02d") in
      let declarations =
        List.map (fun name -> "    " ^ name ^ " : ℕ\n") names
      in
      let prefix =
        "record Wide : Set where\n  field\n" ^ String.concat "" declarations
      in
      let assignments = List.rev_map (fun name -> name ^ " = 0") names in
      let record extra =
        prefix ^ "value : Wide\nvalue = record { "
        ^ String.concat " ; " (assignments @ extra)
        ^ " }\n"
      in
      accepts (record [] ^ "computed : Wide.f00 value ≡ 0\ncomputed = refl\n");
      (* Agda keeps the first assignment to a field and the fields the
         record has, after scope checking the rest, and warns. *)
      let fatal flag = "{-# OPTIONS -W ignore -W" ^ flag ^ " -Werror #-}\n" in
      accepts
        (record [ "f00 = 1"; "f00 = Set" ]
        ^ "computed : Wide.f00 value ≡ 0\ncomputed = refl\n");
      rejects ~options:(fatal "DuplicateFields")
        (record [ "f00 = 1"; "f01 = 1"; "f00 = 2" ])
        "[DuplicateFields] Duplicate fields f00, f01 in record";
      accepts (record [ "bogus = 1"; "missing = λ x → x" ]);
      rejects ~options:(fatal "TooManyFields")
        (record [ "bogus = 1"; "missing = 2"; "bogus = 3" ])
        "[TooManyFields] The record type Wide does not have the fields bogus, \
         missing";
      rejects (record [ "bogus = unknown" ]) "not in scope: unknown";
      rejects (record [ "f00 = unknown" ]) "not in scope: unknown";
      rejects
        (record [ "bogus = let y = 0 in y" ])
        "an ignored record field value of this form");
  it "should diagnose written fields when a module supplies the rest" (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source extra =
        {|
open import Agda.Builtin.Nat using (Nat)
record R : Set where
  field x y : Nat
module M (k : Nat) where
  x = k
  y = k
  extra = k
r : R
r = record { M 2 ; x = 7|}
        ^ extra ^ " }\n"
      in
      accepts ~options ~bare:true (source "");
      rejects ~options ~bare:true (source " ; x = 8") "[DuplicateFields]";
      rejects ~options ~bare:true (source " ; z = 9") "[TooManyFields]");
  it "should fill record fields from applied modules" (fun () ->
      let prefix =
        {|
record Package : Set₁ where
  field
    Carrier : Set
    item : Carrier

module Numbers (n : ℕ) where
  Carrier : Set
  Carrier = ℕ
  item : Carrier
  item = n
|}
      in
      accepts
        (prefix
       ^ {|
from-module : Package
from-module = record { Numbers 4 }

overridden : Package
overridden = record { Numbers 4 ; item = 7 }

selected : Package
selected = record { Numbers 4 using (Carrier) ; item = 8 }

supplied : Package.item from-module ≡ 4
supplied = refl

override : Package.item overridden ≡ 7
override = refl

selection : Package.item selected ≡ 8
selection = refl
|}
        );
      rejects
        (prefix ^ "bad : Package\nbad = record { Numbers 4 ; Numbers 5 }\n")
        "ambiguous record field from modules";
      rejects
        (prefix ^ "bad : Package\nbad = record { Numbers 4 ; item = true }\n")
        "Bool !=< Nat";
      rejects
        (prefix ^ "bad : Package\nbad = record { Numbers 4 ; item = item }\n")
        "not in scope: item");
  it "should infer one shared module argument from the selected fields"
    (fun () ->
      let source =
        {|
record Seed (A : Set) : Set where
  field initial : A
  copy : A
  copy = initial
record Result (A B : Set) : Set where
  field
    initial : A
    copy : B
seed : {A : Set} → Seed (List A)
seed = record { initial = [] }
|}
      in
      accepts
        (source
       ^ {|
result : {A : Set} → Result (List A) (List A)
result = record { Seed seed }
proof : Result.copy (result {ℕ}) ≡ []
proof = refl
filtered : Result (List ℕ) Bool
filtered = record { Seed seed using (initial) ; copy = true }
|}
        );
      rejects
        (source
       ^ "bad : Result (List ℕ) (List Bool)\nbad = record { Seed seed }\n")
        "Nat !=< List lzero Bool";
      rejects
        (source
       ^ "bad : Result (List ℕ) (List Bool)\n\
          bad = record { Seed seed ; initial = [] ; copy = [] }\n")
        "unsolved metavariable";
      rejects (source ^ "module Applied = Seed seed\n") "unsolved metavariable");
  it "should resolve overloaded copatterns in record module arguments"
    (fun () ->
      let source =
        {|
record Source (A : Set) : Set where
  field value : A
record Target (A : Set) : Set where
  field value : A
open Target ⦃...⦄
open Source
identity : {A : Set} → A → A
identity x = x
|}
      in
      accepts
        (source
       ^ {|
example : {A : Set} → Target (A → A)
example = record { Source (λ where .value → identity) }
proof : Target.value (example {ℕ}) 4 ≡ 4
proof = refl
|}
        );
      rejects
        (source
       ^ "bad : Target ℕ\nbad = record { Source (λ where .value → true) }\n")
        "Bool !=< Nat";
      rejects
        (source
       ^ "bad : Target ℕ\n\
          bad = record { Source (λ where .value → identity) ; value = 1 }\n")
        "unsolved metavariable";
      rejects
        (source
       ^ "record Third : Set where\n\
         \  field other : ℕ\n\
          wrong : Third\n\
          wrong = λ where .value → 1\n")
        "not a field of the record type Third");
  it "should pass the written record to an instance projection after a dot"
    (fun () ->
      let source =
        {|
record Box (A : Set) : Set where
  constructor mk
  field value : A
module M {A : Set} (x : Box A) where
  open Box ⦃...⦄
  instance
    _ = x
  get : Box A → A
  get y = y .value
|}
      in
      accepts (source ^ "ok : M.get (mk 1) (mk 2) ≡ 2\nok = refl\n");
      rejects (source ^ "bad : M.get (mk 1) (mk 2) ≡ 1\nbad = refl\n") "!=<");
  it "should check the record before applying an instance field's result"
    (fun () ->
      let source =
        {|
record Box : Set where
  constructor mk
  field value : ℕ → ℕ
open Box ⦃...⦄
instance
  x : Box
  x = mk suc
|}
      in
      accepts (source ^ "ok : (mk suc) .value 3 ≡ 4\nok = refl\n");
      rejects (source ^ "bad : ℕ\nbad = 1 .value\n") "Nat !=< Box");
  it "should project a qualified field at its applied module's type" (fun () ->
      let source =
        {|
module M (A : Set) where
  record R (n : ℕ) : Set where
    constructor mk
    field key : A
  open R public

module Numbers = M ℕ
module Flags = M Bool
|}
      in
      accepts
        (source
       ^ {|
get : Numbers.R 0 → ℕ
get r = r .Numbers.key

example : get (M.mk 7) ≡ 7
example = refl
|}
        );
      rejects
        (source ^ {|
wrong : Flags.R 0 → ℕ
wrong r = r .Numbers.key
|})
        "R Bool 0 !=< R Nat")
