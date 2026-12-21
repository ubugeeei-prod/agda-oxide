let accepts, prelude, rejects = Source_cases.(accepts, prelude, rejects)

let register it =
  it "should retain a family call across two module applications" (fun () ->
      let library =
        {|{-# OPTIONS --safe --without-K #-}
module Library where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
Ω = Σ Set (λ _ → Nat)
holds : Ω → Set
holds (P , _) = P
module Section (A : Set) where
  rec : {P : Ω} → (A → holds P) → A → holds P
  rec f x = f x
module Export (B : Set) where
  open Section B public
|}
      in
      let modules = [ ("Library", library) ] in
      let source options argument =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K %s #-}
module test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Library
open Export Nat
example : (Q : Ω) → (Nat → holds Q) → Nat → holds Q
example Q f x = rec %s f x
|}
          options argument
      in
      let lossy = "--lossy-unification" in
      accepts ~bare:true ~modules (source lossy "");
      accepts ~bare:true ~modules (source "" "{Q}");
      rejects ~bare:true ~modules (source "" "") "unsolved metavariable";
      rejects ~bare:true ~modules (source lossy "{Nat , zero}") "!=<");
  it
    "should keep remaining parent arguments explicit when opening a copied \
     record" (fun () ->
      let source arguments =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero)

module M (A : Set) (a : A) where
  record R (X : Set) : Set where
    field
      get : {i j : Nat} → Nat → Nat

open M Nat using (R)
test : R zero Nat → Nat
test r = get {zero} {zero} zero
  where
  open R %s using (get)
|}
          arguments
      in
      accepts ~bare:true (source "_ r");
      accepts ~bare:true (source "zero r");
      rejects ~bare:true (source "r") "!=<";
      rejects ~bare:true (source "{zero} r") "unexpected hidden argument");
  it "should resolve closed operators before counting module arguments"
    (fun () ->
      let source =
        {|
[_] : ℕ → ℕ
[ n ] = suc n
module Take {x : ℕ} (a b : ℕ) where
  result = x + (a + b)
|}
      in
      accepts
        (source
       ^ {|
module Left = Take {x = 1} [ 2 ] 4
module Right = Take {x = 1} 2 [ [ 3 ] ]
module Both n = Take {1} [ n ] [ 3 ]
open Take {x = 2} [ 1 ] [ 2 ] using (result)
a : Left.result ≡ 8
a = refl
b : Right.result ≡ 8
b = refl
c : Both.result 5 ≡ 11
c = refl
d : result ≡ 7
d = refl
|}
        );
      rejects
        (source ^ "module Extra = Take {1} [ 2 ] 4 5\n")
        "the module takes 3 arguments, hidden ones included, but is given 4";
      rejects
        (source ^ "module Short = Take {1} [ 2 4\n")
        "could not parse module arguments";
      rejects (source ^ "module Wrong = Take {1} [ Set ] 4\n") "Set₁ !=< Nat");
  it "should bound nested module arguments by the caller's step budget"
    (fun () ->
      let source =
        Source.of_string
          ("module Test where\n" ^ prelude
         ^ {|
[_] : ℕ → ℕ
[ n ] = suc n
module Take (x : ℕ) where
  result = x
module Use = Take [ [ [ [ 0 ] ] ] ]
eq : Use.result ≡ 4
eq = refl
|}
          )
      in
      let check max_steps = Check.run ~max_steps source in
      let steps = Source_cases.least_steps ~limit:10_000 check in
      ignore (Result.get_ok (check steps));
      Test.assert_eq ~expected:Check.Resource
        (Result.get_error (check (steps - 1))).kind);
  it "should resolve a qualified opening delimiter with an unqualified tail"
    (fun () ->
      accepts
        {|
module Wrap where
  [_] : ℕ → ℕ
  [ n ] = suc n
module Take (x y : ℕ) where
  result = x + y
module Use = Take 3 Wrap.[ 4 ]
eq : Use.result ≡ 8
eq = refl
|});
  it "should discard operator readings that consume the module head" (fun () ->
      let source =
        {|
_t_ : ℕ → ℕ → ℕ
a t b = a + b
module Take (x y z : ℕ) where
  result = y
module Use = Take 1 t 3
eq : Use.result ≡ 4
eq = refl
|}
      in
      accepts ("t : ℕ\nt = 4\n" ^ source);
      rejects source "could not parse module arguments");
  it "should reject two argument readings before consulting arity" (fun () ->
      rejects
        {|
first last : ℕ
first = 1
last = 2
first_last : ℕ → ℕ
first n last = n
module Take (x y z : ℕ) where
  result = y
module Use = Take first 1 last
|}
        "ambiguous module arguments");
  it "should specialize named functions without expanding their result"
    (fun () ->
      let check eval_mode max_steps height rhs name =
        let source =
          Source.of_string
            (Printf.sprintf
               {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tree : Set where
  tip : Nat → Tree
  fork : Tree → Tree → Tree
grow : Nat → Nat → Tree
grow zero x = tip x
grow (suc n) x = fork (grow n x) (grow n (suc x))
big : Nat → Tree
big = grow %d
data Witness (t : Tree) : Set where
  proof : Witness t
module Take (f : Nat → Tree) where
  check : (n : Nat) → Witness (f n) → Nat
  check _ _ = zero
  count : Nat
  count = zero
answer : Nat → Nat
answer n = %s
  where open Take %s
|}
               height rhs name)
        in
        Check.run ~eval_mode ~max_steps ~path:"Demo.agda" source
      in
      List.iter
        (fun mode ->
          Test.assert_eq ~expected:12
            (Check.declarations
               (Result.get_ok (check mode 6500 12 "count" "big")));
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check mode 100 12 "count" "big")).kind;
          let reject rhs name message =
            let d = Result.get_error (check mode 6500 3 rhs name) in
            Test.assert_eq ~expected:Check.Typing d.kind;
            Test.require (Test.contains d.message message) d.message
          in
          reject "check n 0" "big" "!=<";
          reject "count" "_" "unsolved metavariable")
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should substitute module arguments under reclosed lambdas" (fun () ->
      let core = Term.create () in
      let binder = Term.explicit "x" in
      let parameter = Term.Sort Term.Level_universe in
      let inherited =
        {
          binder with
          Term.transport_levels = Term.Open_levels (Term.Var 1, Term.Var 2);
        }
      in
      let body = Term.Lam (inherited, Term.App (Term.Var 1, Term.Var 0)) in
      let member = Term.Pi (binder, parameter, body) in
      Test.assert_eq
        ~expected:(Some (Term.Lam (binder, Term.App (parameter, Term.Var 0))))
        (Applied_modules.specialized_member_type core ~shift:false
           [| parameter |] 1 member);
      Test.assert_eq
        ~expected:(Some (Term.Lam (binder, Term.App (Term.Var 1, Term.Var 0))))
        (Applied_modules.specialized_member_type core ~shift:true
           [| Term.Var 0 |] 1 member));
  it
    "should check opened fields indexed by a record builder under local binders"
    (fun () ->
      let source recursion target =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Primitive using (Level)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
record Box : Set where
  constructor box
  field n : Nat
make : Level → Box
make _ = box zero
record R (p : Box) : Set where
  field at : (x : Nat) → x ≡ Box.n p
record T (ℓ : Level) : Set where
  inductive
  field r : R (make ℓ)
%s
  open R r using (at)
  field test : at zero ≡ at zero
  example : zero ≡ %s
  example = at zero
|}
          recursion target
      in
      accepts ~bare:true (source "" "zero");
      rejects ~bare:true (source "" "suc zero") "0 ≡ 0 !=< 0 ≡ 1";
      rejects ~bare:true
        (source "  field negative : T ℓ → Nat\n" "zero")
        "not strictly positive");
  it
    "should rename hidden projection parameters without expanding record \
     indices" (fun () ->
      let source depth =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Primitive using (Level)
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tree : Set where
  leaf : Tree
  pair : Tree → Tree → Tree
build : Nat → Tree → Tree
build zero x = x
build (suc n) x = pair (build n x) (build n x)
record Box : Set where
  constructor box
  field tree : Tree → Tree
make : Level → Box
make _ = box (λ x → build %d x)
record Family (l : Level) (b : Box) : Set where
  field value : Tree
record Packed (ℓ : Level) : Set where
  field payload : Family ℓ (make ℓ)
module Use (k : Level) {ℓ} (p : Packed ℓ) where
  open Packed p public using (payload)
|}
          depth
      in
      let local receiver result =
        Printf.sprintf
          {|
view : ∀ {ℓ} → Packed ℓ → Tree
view p = %s
  where
  open Packed %s using (payload)
|}
          result receiver
      in
      let wrapper =
        {|
record Wrapper (ℓ : Level) : Set where
  field p : Packed ℓ
  open Packed p public using (payload)
|}
      in
      let builder =
        {|
factory : (ℓ : Level) → Packed ℓ
factory _ = record { payload = record { value = leaf } }
module Applied (ℓ : Level) where
  open Packed (factory ℓ) public using (payload)
|}
      in
      let input =
        Source.of_string (source 12 ^ local "p" "leaf" ^ wrapper ^ builder)
      in
      let check max_steps = Check.run ~max_steps input in
      let steps = Source_cases.least_steps ~limit:3000 check in
      ignore (Result.get_ok (check steps));
      Test.assert_eq ~expected:Check.Resource
        (Result.get_error (check (steps - 1))).kind;
      let read index =
        source 0 ^ "  read : Family " ^ index ^ " (make ℓ)\n  read = payload\n"
      in
      accepts ~bare:true (read "ℓ");
      rejects ~bare:true (read "k") "!=<";
      rejects ~bare:true (source 0 ^ local "p" "payload") "!=< Tree";
      rejects ~bare:true (source 0 ^ local "_" "leaf") "unsolved metavariable";
      let project index =
        source 0 ^ wrapper
        ^ Printf.sprintf
            {|read : ∀ {i j : Level} → Wrapper i → Family %s (make i)
read p = Wrapper.payload p
|}
            index
      in
      accepts ~bare:true (project "i");
      rejects ~bare:true (project "j") "Wrapper i !=< Wrapper j";
      let applied index =
        source 0 ^ builder
        ^ Printf.sprintf
            {|read : ∀ (i j : Level) → Family %s (make i)
read i j = Applied.payload i
|}
            index
      in
      accepts ~bare:true (applied "i");
      rejects ~bare:true (applied "j") "!=< Family j");
  it "should check erased modules and aliases under fatal warnings" (fun () ->
      let options = "{-# OPTIONS --safe --erasure -Werror #-}\n" in
      let declarations =
        {|
module Demo where
module @0 _ where
  secret : Set₁
  secret = Set
module P (X : Set₁) where
  Y = X
module @erased Q (@0 X : Set₁) = P X
|}
      in
      List.iter
        (fun rhs ->
          let value = "a : Set₁\na = " ^ rhs ^ "\n" in
          accepts ~bare:true ~options (declarations ^ "@0 " ^ value);
          rejects ~bare:true ~options (declarations ^ value)
            "[DefinitionIsErased]")
        [ "secret"; "Q.Y Set" ]);
  let options = "{-# OPTIONS --erasure #-}\n" in
  it "should keep explicit and inferred members of erased modules erased"
    (fun () ->
      let declarations =
        {|
module @0 M where
  f : @0 ℕ → ℕ
  f n = n
  v = 1
  data D : Set where
    c : D
  record R : Set where
    constructor mk
    field x : ℕ
open M
|}
      in
      List.iter
        (fun value ->
          accepts ~options (declarations ^ "@0 " ^ value);
          rejects ~options (declarations ^ value) "[DefinitionIsErased]")
        [
          "a : ℕ\na = f 1\n";
          "a : ℕ\na = v\n";
          "a : D\na = c\n";
          "a : Set\na = D\n";
          "a : R\na = mk 1\n";
          "a : R → ℕ\na r = R.x r\n";
        ];
      let literal = "a : R\na = record { x = 1 }\n" in
      accepts ~options (declarations ^ "@0 " ^ literal);
      rejects ~options (declarations ^ literal) "[RecordIsErased]";
      rejects declarations "[AttributeKindNotEnabled]");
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
  it "should keep an irrelevant module member in irrelevant positions"
    (fun () ->
      let declarations =
        {|
module M (n : ℕ) where
  .hidden : ℕ
  hidden = n
module Applied = M 2
read : .ℕ → ℕ
read _ = 3
ok : read Applied.hidden ≡ 3
ok = refl
|}
      in
      accepts declarations;
      rejects
        (declarations ^ "bad : ℕ\nbad = Applied.hidden\n")
        "is declared irrelevant");
  it "should preserve erasure when applying a parameterized module" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let declarations =
        {|module M (b : Bool) where
  @0 hidden : Bool
  hidden = b
  visible : Bool
  visible = b
module Applied = M true
|}
      in
      accepts ~options
        (declarations
       ^ {|@0 useHidden : Bool
useHidden = Applied.hidden
useVisible : Bool
useVisible = Applied.visible
|}
        );
      rejects ~options
        (declarations ^ "bad : Bool\nbad = Applied.hidden\n")
        "[DefinitionIsErased] Identifier Applied.hidden");
  it "should erase module members copied inside an erased definition" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let declarations =
        {|module M (b : Bool) where
  module Inner where
    visible : Bool
    visible = b
@0 T : @0 Bool → Set
T b = Bool
  module T where
    module N = M b
|}
      in
      accepts ~options
        (declarations ^ "@0 good : @0 Bool → Bool\ngood = T.N.Inner.visible\n");
      rejects ~options
        (declarations ^ "bad : @0 Bool → Bool\nbad = T.N.Inner.visible\n")
        "[DefinitionIsErased] Identifier T.N.Inner.visible");
  it "should preserve erasure when copying record fields as instance arguments"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      rejects ~options
        {|record R : Set where
  field @0 hidden : Bool
module Applied = R {{...}}
bad : {{r : R}} → Bool
bad = Applied.hidden
|}
        "[DefinitionIsErased] Identifier Applied.hidden");
  it "should hide the captured parameters of an instance projection" (fun () ->
      let source relation =
        {|
open import Agda.Builtin.Equality using (_≡_)

module _ (G : Set) where
  module _ (X : Set) where
    record Action : Set where
      infixl 5 _·_
      field _·_ : G → X → X
    open Action ⦃...⦄ public using (_·_)

    record Space : Set where
      field ⦃ act ⦄ : Action
    open Space ⦃...⦄ public using (act)

  module Abilities (X Y : Set) ⦃ _ : Space X ⦄ ⦃ _ : Space Y ⦄ where
    record Hom : Set where
      field
        F : X → Y
        equivariant : ∀ {g : G} {x : X} → |}
        ^ relation ^ "\n"
      in
      let options = "{-# OPTIONS --safe #-}\n" in
      accepts ~bare:true ~options (source "F (g · x) ≡ g · F x");
      accepts ~bare:true ~options
        (source "F (_·_ {X = X} g x) ≡ _·_ {X = Y} g (F x)");
      rejects ~bare:true ~options
        (source "F (_·_ X g x) ≡ _·_ Y g (F x)")
        "Set !=< G");
  it "should make the parent's final parameter the instance under a submodule"
    (fun () ->
      let nested = {|  module Deep (m : ℕ) where
    y : ℕ
    y = m
|} in
      let instantiate = "module Inst = Parent {{...}}\n" in
      rejects
        ("module Parent where\n" ^ nested ^ instantiate)
        "the module is not parameterized";
      let parent = "module Parent (n : ℕ) where\n" ^ nested in
      let instance = "instance\n  two : ℕ\n  two = 2\n" in
      let applied = parent ^ instantiate ^ instance in
      accepts (applied ^ "inner : Inst.Deep.y 7 ≡ 7\ninner = refl\n");
      rejects (applied ^ "wrong : Inst.Deep.y 7 ≡ 2\nwrong = refl\n") "!=<";
      accepts
        (parent ^ "    x : ℕ\n    x = n\n" ^ instantiate ^ instance
       ^ "outer : Inst.Deep.x 7 ≡ 2\nouter = refl\n");
      accepts
        (parent ^ "module Applied = Parent 2\nmodule Deep = Applied.Deep 7\n"
       ^ "law : Deep.y ≡ 7\nlaw = refl\n"));
  it "should copy syntax through instance application" (fun () ->
      let declarations =
        {|
module M (n : ℕ) where
  plus : ℕ → ℕ
  plus m = n + m
  syntax plus m = ⟪ m ⟫
module N = M {{...}}
|}
      in
      let use = "test : N.⟪ 3 ⟫ ≡ 5\ntest = refl\n" in
      rejects (declarations ^ use) "No instance of type";
      accepts (declarations ^ "instance\n  two : ℕ\n  two = 2\n" ^ use));
  it "should infer local module arguments from their use" (fun () ->
      let declarations =
        {|
module Identity (A : Set) (impl : A → A) where
  run : A → A
  run = impl
|}
      in
      accepts
        (declarations
       ^ {|
natural : ℕ → ℕ
natural = run
  where open Identity _ (λ x → x)

computed : natural 7 ≡ 7
computed = refl
|}
        );
      rejects
        (declarations
       ^ {|
constant : ℕ
constant = 0
  where open Identity _ (λ x → x)
|})
        "unsolved metavariable")
