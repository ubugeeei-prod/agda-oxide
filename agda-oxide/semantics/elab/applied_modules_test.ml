let describe = Test.describe
let accepts, prelude, rejects = Source_cases.(accepts, prelude, rejects)

let () =
  describe "applied_modules" @@ fun it ->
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
      let checked = Result.get_ok (check 10_000) in
      let steps = 10_000 - Check.remaining_steps checked in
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
  it "should substitute module arguments under reclosed lambdas" (fun () ->
      let core = Core.create () in
      let binder = Core.explicit "x" in
      let parameter = Core.Sort Core.Level_universe in
      let inherited =
        {
          binder with
          Core.transport_levels = Core.Open_levels (Core.Var 1, Core.Var 2);
        }
      in
      let body = Core.Lam (inherited, Core.App (Core.Var 1, Core.Var 0)) in
      let member = Core.Pi (binder, parameter, body) in
      Test.assert_eq
        ~expected:(Some (Core.Lam (binder, Core.App (parameter, Core.Var 0))))
        (Applied_modules.specialized_member_type core ~shift:false
           [| parameter |] 1 member);
      Test.assert_eq
        ~expected:(Some (Core.Lam (binder, Core.App (Core.Var 1, Core.Var 0))))
        (Applied_modules.specialized_member_type core ~shift:true
           [| Core.Var 0 |] 1 member));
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
      let steps = 3000 - Check.remaining_steps (Result.get_ok (check 3000)) in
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
        "unsolved metavariable");
  let pair =
    {|
record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
  both : A → B → Pair A B
  both x y = record { fst = x ; snd = y }
|}
  in

  let parameterized =
    {|
module M (A : Set) (x : A) where
  id : A → A
  id y = y
  it : A
  it = x
  module Inner where
    twice : A
    twice = id it
|}
  in
  it
    "should require the application to determine an unannotated alias parameter"
    (fun () ->
      rejects
        (parameterized ^ "module Unused {x} = M ℕ zero\n")
        "unsolved metavariable");
  it "should ensure that a record is opened for one value" (fun () ->
      accepts
        (pair
       ^ {|
p : Pair ℕ Bool
p = 1 , true
open Pair p
a : fst ≡ 1
a = refl
b : snd ≡ true
b = refl
c : both 2 false ≡ (2 , false)
c = refl
module P = Pair p
d : P.fst ≡ 1
d = refl
|}
        );
      (* The names follow the directive; what it leaves out is not copied. *)
      accepts
        (pair
       ^ {|
q : Pair ℕ Bool
q = 1 , true
open Pair q using (fst) renaming (snd to second)
a : fst ≡ 1
a = refl
b : second ≡ true
b = refl
|}
        );
      rejects
        (pair
       ^ "q : Pair ℕ Bool\n\
          q = 1 , true\n\
          open Pair q using (fst)\n\
          c : Bool\n\
          c = snd\n")
        "not in scope: snd";
      (* In a local block the value may be a variable. *)
      accepts
        (pair
       ^ {|
f : Pair ℕ Bool → ℕ
f p = fst
  where open Pair p
a : f (4 , true) ≡ 4
a = refl
g : Pair ℕ Bool → ℕ
g p = let open Pair p in fst
b : g (5 , false) ≡ 5
b = refl
|}
        ));
  it "should copy signatures without unfolding a closed record argument"
    (fun () ->
      let declarations depth =
        Printf.sprintf
          {|
data T : Set where
  leaf : T
  fork : T → T → T

build : ℕ → T
build zero = leaf
build (suc n) = fork (build n) (build n)

record R : Set where
  constructor box
  field tree : ℕ → T

large : R
large = box (λ _ → build %d)

data At (k : ℕ) (r : R) (n : ℕ) : Set where
  here : At k r n

module Use (k : ℕ) (r : R) where
  witness : (n : ℕ) → At k r n
  witness n = here

module Copy = Use 2 large
|}
          depth
      in
      (* Copying the signature should not construct the 65,536 leaves. *)
      let source =
        Source.of_string ("module Test where\n" ^ prelude ^ declarations 16)
      in
      let check max_steps = Check.run ~max_steps source in
      let checked = Result.get_ok (check 10_000) in
      let steps = 10_000 - Check.remaining_steps checked in
      Test.assert_eq ~expected:Check.Resource
        (Result.get_error (check (steps - 1))).kind;
      accepts
        (declarations 3
       ^ {|
test : At 2 large 3
test = Copy.witness 3

computes : test ≡ here
computes = refl
|}
        );
      List.iter
        (fun expected ->
          rejects
            (declarations 3 ^ "bad : " ^ expected ^ "\nbad = Copy.witness 3\n")
            "!=<")
        [ "At 3 large 3"; "At 2 large 2"; "At 2 (box (λ _ → leaf)) 3" ]);
  it "should ensure that a module is applied to its parameters" (fun () ->
      accepts
        (parameterized
       ^ {|
open M ℕ 3
a : it ≡ 3
a = refl
b : Inner.twice ≡ 3
b = refl
module N = M Bool true
c : N.it ≡ true
c = refl
d : N.Inner.twice ≡ true
d = refl
|}
        );
      (* With fewer arguments the rest are still asked for. *)
      accepts
        (parameterized
       ^ {|
open M ℕ
a : it 3 ≡ 3
a = refl
module N = M ℕ
b : N.id 4 5 ≡ 5
b = refl
|}
        );
      rejects
        (parameterized ^ "open M ℕ 3 4\n")
        "the module takes 2 arguments, hidden ones included, but is given 3";
      rejects (parameterized ^ "open M ℕ true\n") "Bool !=< Nat";
      (* A parent and its nested definitions share the parent's parameters. *)
      accepts
        {|
module Outer (A : Set) where
  module Inner where
    pick : A → A
    pick a = a
module O = Outer ℕ
x : O.Inner.pick 3 ≡ 3
x = refl
|};
      rejects
        "module Outer (A : Set) where\n\
        \  module Inner where\n\
        \    pick : A → A\n\
        \    pick a = a\n\
         module O = Outer ℕ ℕ\n"
        "the module takes 1 argument, hidden ones included, but is given 2");
  it "should preserve parameters of a re-exported module" (fun () ->
      let definitions =
        {|
module Original (n : ℕ) where
  from-original : ℕ
  from-original = n

module Container (k : ℕ) where
  open Original public
  own : ℕ
  own = k

module Applied = Container 4
|}
      in
      accepts
        (definitions
       ^ {|
keeps-foreign : Applied.from-original 3 ≡ 3
keeps-foreign = refl
gets-own : Applied.own ≡ 4
gets-own = refl
|}
        );
      rejects (definitions ^ "bad : ℕ\nbad = Applied.from-original\n") "!=<");
  it "should take the context hidden in a copy that still projects" (fun () ->
      (* Agda's addConstant hides the context of a copied projection, except
         an instance slot and a record value the copy was given. The module
         it was copied into still takes its parameters as they are bound.
         Pinned Agda 2.8.0 agrees on each case. *)
      let base =
        {|
module Base (F : Set) where
  record R (x : F) : Set where
    field f : F

module Re (F : Set) where
  open Base F public

module Uses (n : ℕ) (r : Base.R ℕ n) where
  open Base.R r public

module Instanced {{d : ℕ}} (F : Set) where
  open Base F public
|}
      in
      accepts
        (base
       ^ {|
hidden : {x : ℕ} → Re.R ℕ x → ℕ
hidden r = Re.R.f r

section : Re.R ℕ 0 → ℕ
section r = Y.f
  where module Y = Re.R ℕ r

last : Base.R ℕ 3 → ℕ
last r = Uses.f r

instance
  default : ℕ
  default = 0

instanced : {x : ℕ} → Instanced.R ℕ x → ℕ
instanced r = Instanced.R.f {{default}} r
|}
        );
      rejects
        (base ^ "visible : {x : ℕ} → Re.R ℕ x → ℕ\nvisible r = Re.R.f ℕ r\n")
        "!=<";
      rejects (base ^ "given : Base.R ℕ 3 → ℕ\ngiven r = Uses.f 3 r\n") "!=<";
      (* A copy given the record value is no projection: it takes the
         context as it is bound. *)
      accepts
        (base
       ^ {|
module Fixed (r : Base.R ℕ 1) (n : ℕ) where
  open Base.R r public

fixed : Base.R ℕ 1 → ℕ
fixed r = Fixed.f r 2
|}
        ));
  it "should supply the record receiver to its nested module once" (fun () ->
      let nested =
        {|
record Ops : Set where
  field seed : ℕ
  module Offset (k : ℕ) where
    value : ℕ
    value = k + seed

record Use : Set where
  field ops : Ops
  open Ops ops
  field proof : (n : ℕ) → let open Offset n in value ≡ n + Ops.seed ops

ops : Ops
ops = record { seed = 3 }
module Applied = Ops ops
|}
      in
      accepts
        (nested
       ^ {|
module At = Applied.Offset 2
computed : At.value ≡ 5
computed = refl
|}
        );
      rejects
        (nested
       ^ "module At = Applied.Offset 2\nwrong : At.value ≡ 4\nwrong = refl\n")
        "!=<";
      rejects (nested ^ "module Missing = Ops.Offset 2\n") "Nat !=< Ops";
      rejects
        (nested ^ "module Extra = Applied.Offset ops 2\n")
        "the module takes 1 argument");
  it "should specialize a nested parameter depending on the receiver" (fun () ->
      let family =
        {|
record Family : Set₁ where
  field A : Set
  module Fiber (x : A) where
    value : A
    value = x

numbers : Family
numbers = record { A = ℕ }
module N = Family numbers
|}
      in
      accepts
        (family
       ^ "module One = N.Fiber 1\ncheck : One.value ≡ 1\ncheck = refl\n");
      rejects (family ^ "module Wrong = N.Fiber true\n") "Bool !=< Nat");
  it "should pass on the submodules of an applied module it re-exports"
    (fun () ->
      (* What the record module of an applied module still takes are its own
         parameters, so applying the re-export to a record value works.
         Re-exporting a module that still takes its parameters keeps them
         out of the re-exporting module's. Pinned Agda 2.8.0 checks both. *)
      accepts
        {|
module Base (X : Set) where
  record R (A : Set) : Set where
    field get : A → X
  postulate other : X → X

module Core (Y : Set) where
  module B = Base Y
  module Short where
    open B public using (module R)
  module Aliased where
    open module A = B public using (module R)
  module Unapplied where
    open Base public using (module R)
  same : Y → Y
  same y = y

module Use = Core ℕ

read : Base.R ℕ ℕ → ℕ
read r = U.get 0
  where module U = Use.Short.R r

aliased : Base.R ℕ ℕ → ℕ
aliased r = V.get 0
  where module V = Use.Aliased.R r

unapplied : Base.R ℕ ℕ → ℕ
unapplied r = Use.Unapplied.R.get r 0
|});
  it "should specialize only the lexical captures of a re-export" (fun () ->
      accepts
        {|
module Parent (base : ℕ) where
  module Original (x : ℕ) where
    from-original : ℕ
    from-original = base + x
  module Container (k : ℕ) where
    open Original public
    own : ℕ
    own = base + k
  anchor : ℕ
  anchor = base

module Direct = Parent.Container 4 5
keeps-foreign : Direct.from-original 6 ≡ 10
keeps-foreign = refl
gets-both : Direct.own ≡ 9
gets-both = refl

module Applied = Parent 4
module Then = Applied.Container 5
same-foreign : Then.from-original 6 ≡ 10
same-foreign = refl
|});
  it "should leave an import out of the module whose name it starts with"
    (fun () ->
      (* Agda keeps imported paths apart from modules: applying the record
         module [Ns] copies nothing of [Ns.Inner]. Pinned Agda 2.8.0 checks
         this. *)
      let modules =
        [
          ( "Ns.Inner",
            "module Ns.Inner (X : Set) where\npostulate thing : X → X\n" );
        ]
      in
      accepts ~modules
        {|
record Ns (A : Set) : Set where
  field n : A

import Ns.Inner

get : Ns ℕ → ℕ
get r = n
  where open Ns r

used : (X : Set) → X → X
used = Ns.Inner.thing
|});
  it "should ensure that a file is applied where it is imported" (fun () ->
      let file =
        ( "Param",
          {|module Param (A : Set) (x : A) where
it : A
it = x
id : A → A
id y = y
module Inner where
  twice : A
  twice = id it
|}
        )
      in
      let modules = [ file ] in
      accepts ~modules
        {|
open import Agda.Builtin.Reflection
open import Param ℕ 3
a : it ≡ 3
a = refl
b : Inner.twice ≡ 3
b = refl
import Param Bool true as P
c : P.it ≡ true
c = refl
copiedName : primShowQName (quote P.Inner.twice) ≡ "test.P.Inner.twice"
copiedName = refl
import Param
d : Param.id ℕ 3 4 ≡ 4
d = refl
|};
      (* The arguments may be variables of the importing module. *)
      accepts ~modules
        "module _ (B : Set) (y : B) where\n\
        \  open import Param B y using (it)\n\
        \  a : it ≡ y\n\
        \  a = refl\n";
      (* The file's own name is not bound by such an import, *)
      rejects ~modules "open import Param ℕ 3\nc : ℕ\nc = Param.it\n"
        "not in scope: Param.it";
      (* and an import that neither opens nor names the result is refused. *)
      rejects ~modules "import Param ℕ 3\n"
        "an import with arguments needs open, or as and a name";
      rejects ~modules "open import Param ℕ true\n" "Bool !=< Nat");
  it "should infer a record from an applied import" (fun () ->
      let library =
        ( "Library",
          {|
module Library (A : Set) where
record Item : Set where
  field item : A
|}
        )
      in
      accepts ~modules:[ library ]
        {|
open import Library ℕ
outside : Item
outside = nested
  where nested = record { item = 3 }

computed : Item.item outside ≡ 3
computed = refl
|});
  it "should ensure that an applied module opened in a record belongs to it"
    (fun () ->
      (* [open M A get public] inside a record: what it brings takes a value of
     the record, like the record's own declarations. *)
      accepts
        (parameterized
       ^ {|
record Wrap (A : Set) : Set where
  field
    get : A
  open M A get public
  again : A
  again = it
w : Wrap ℕ
w = record { get = 7 }
a : Wrap.it w ≡ 7
a = refl
b : Wrap.again w ≡ 7
b = refl
c : Wrap.id w 3 ≡ 3
c = refl
open Wrap w
d : it ≡ 7
d = refl
|}
        );
      (* The way bundles are built: a record made from the fields of another,
     and that record's module opened for it. *)
      accepts
        {|
record Setoid : Set₁ where
  infix 4 _≈_
  field
    Carrier : Set
    _≈_ : Carrier → Carrier → Set
  infix 4 _≉_
  _≉_ : Carrier → Carrier → Set
  x ≉ y = x ≈ y → ⊥
record Magma : Set₁ where
  infix 4 _≈_
  infixl 7 _∙_
  field
    Carrier : Set
    _≈_ : Carrier → Carrier → Set
    _∙_ : Carrier → Carrier → Carrier
  setoid : Setoid
  setoid = record { _≈_ = _≈_ }
  open Setoid setoid public using (_≉_)
nat : Magma
nat = record { _≈_ = _≡_ ; _∙_ = _+_ }
a : Magma._≉_ nat 1 2
a ()
b : Setoid.Carrier (Magma.setoid nat) ≡ ℕ
b = refl
|});
  it "should copy a syntax declaration into an applied module" (fun () ->
      (* Pinned Agda 2.8.0 checks both uses. *)
      let applied =
        {|
module N (A : Set) where
  postulate f : A → A
  syntax f x = ⟪ x ⟫

module O = N ℕ
|}
      in
      accepts (applied ^ "y : ℕ → ℕ\ny x = O.⟪ x ⟫\n");
      accepts (applied ^ "open O\ny : ℕ → ℕ\ny x = ⟪ x ⟫\n"));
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

(* Generated module applications, opens, and re-exports, compared with
   pinned Agda 2.8.0. A wrong acceptance here is a scope leak. *)
let () =
  describe "module system differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* Each template sits in its own module [W<d>] so that its opens stay
     local, and comes right or, one time in four, with one mistake: a
     private, hidden, renamed-away, or not re-exported name, an ambiguous
     defined name, or a parameter left unapplied. *)
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for d = 0 to pick state 3 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let n = 1 + pick state 3 in
      let w lines =
        add (Printf.sprintf "module W%d where\n" d);
        List.iter
          (fun line -> Buffer.add_string buffer ("  " ^ line ^ "\n"))
          lines
      in
      let t body = [ "t : ℕ"; "t = " ^ body ] in
      match pick state 18 with
      | 0 ->
          w (("module A = M " ^ string_of_int n) :: t (pick2 "A.k" "A.hidden"))
      | 1 ->
          w
            (Printf.sprintf "open M %d using (k%s)" n (pick2 "" "; mk")
            :: t (pick2 "k" "deep"))
      | 2 ->
          w
            (Printf.sprintf "open M %d hiding (k)" n
            :: t (pick2 "Inner.deep" "k"))
      | 3 ->
          w (Printf.sprintf "open M %d renaming (k to j)" n :: t (pick2 "j" "k"))
      | 4 ->
          w
            ([
               "module P where";
               Printf.sprintf "  open M %d %susing (k)" n (pick2 "public " "");
             ]
            @ t "P.k")
      | 5 ->
          w
            (Printf.sprintf "module B = M.Inner%s"
               (pick2 (" " ^ string_of_int n) "")
            :: t "B.deep")
      | 6 ->
          w
            ([
               Printf.sprintf "open M %d using (k)" n;
               Printf.sprintf "open M %d %s" (n + 1)
                 (pick2 "renaming (k to k2)" "using (k)");
             ]
            @ t "k")
      | 7 ->
          w
            [
              Printf.sprintf "open M %d using (mk)" n;
              Printf.sprintf "open M %d using (mk)" (n + 1);
              Printf.sprintf "u : M.T %d" (if wrong then n + 2 else n);
              "u = mk";
            ]
      | 8 -> w (t (pick2 (Printf.sprintf "M.k %d" n) "M.k"))
      | 9 ->
          w [ Printf.sprintf "open M %d %s" n (pick2 "public" "") ];
          add (Printf.sprintf "u%d : ℕ\nu%d = W%d.k\n" d d d)
      | 10 ->
          w
            [
              "private"; "  p : ℕ"; "  p = " ^ string_of_int n; "q : ℕ"; "q = p";
            ];
          add (Printf.sprintf "u%d : ℕ\nu%d = W%d.%s\n" d d d (pick2 "q" "p"))
      | 11 ->
          w
            [
              Printf.sprintf "module A = M %d" (if wrong then n + 1 else n);
              Printf.sprintf "u : M.T %d → ℕ" n;
              "u A.mk = 0";
            ]
      | 12 ->
          w
            (Printf.sprintf "open M %d renaming (Inner to I)" n
            :: t (pick2 "I.deep" "Inner.deep"))
      | 13 ->
          w
            ([
               "k : ℕ";
               "k = 0";
               Printf.sprintf "open M %d %s" n
                 (pick2 "renaming (k to k1)" "using (k)");
             ]
            @ t "k")
      | 14 ->
          w
            ([ "module _ (m : ℕ) where"; "  g : ℕ"; "  g = m" ]
            @ t (pick2 (Printf.sprintf "g %d" n) "g"))
      | 15 ->
          w
            ([ "open R" ]
            @ t (pick2 (Printf.sprintf "f (record { f = %d })" n) "f"))
      | 16 ->
          w
            ([
               "module P where";
               Printf.sprintf "  open M %d public renaming (k to j)" n;
             ]
            @ t (pick2 "P.j" "P.k"))
      | _ ->
          w
            ([
               Printf.sprintf "module A = M %d using (Inner)" n; "open A.Inner";
             ]
            @ t (pick2 "deep" "A.k"))
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude
    ^ "module M (n : ℕ) where\n\
      \  k : ℕ\n\
      \  k = n\n\
      \  data T : Set where\n\
      \    mk : T\n\
      \  private\n\
      \    hidden : ℕ\n\
      \    hidden = n\n\
      \  module Inner where\n\
      \    deep : ℕ\n\
      \    deep = suc n\n\
       record R : Set where\n\
      \  field\n\
      \    f : ℕ\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "S%d" i, generate state))
  in
  match Sys.getenv_opt "AGX_MODULES_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_MODULES_SEED") in
          let count = int_of_string (Sys.getenv "AGX_MODULES_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases seed count))
  | None ->
      (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 1, in order:
         [A]ccepted or [R]ejected. *)
      let agda =
        "RRRRRRRRAARARRRARARRRRRRRARRARRARRRARRARARARRARARRRAAAARARAAAAAAARRRAAAAAARARAAAAARAARRARRARARARARRRAARRRRRRARAARRRARRAAARAARRRARAAARRAAAARAARRRRRARRRAARRRRARAARRARRRARARARARAAAAAARRAAARRRARARARARARARRARRARRRRRARRRARRAARRAARRARARAARRRAAAAARARARARAAARRRAARRRARARRARRRRRRARRAARRAAARRRRRAARRRRRRRRRAARARARRRRRRARRRARAARARARRAARARRAARRARAARARARRAAARRARARAAAAAAARRRRAARRRAAAARAARARRRRRRRARRRRRARRAAAAARAAARARRRAAARAARRARRRAARRAARRAAARRRARRRRRAAARARARRRRRRARRARRRRARRARAARRARRARARARAARARARRRAAAAARRRAARRAARRRRRRRRRRARARRRAARRRARRARRRRRAARARRRARRAAAAARAARRARARAAAARAARAARRRRRRAARRRRRRRRARRARARRRRARARRRRARARARRARARRARRAARRAAARARARAAAAARAAAAARAAAAARRRAARRRRRAARARRRARRRRARARAAAARRAARRRAARRRAAARRAARRRAAARRARARRRARRARRRARRRARRARAARRRRRRRARRRRARARRRAARARRARRARRRARAAAARAAARARAARRARRAARARRAARARRARARAAAAARRARARARRARRRARRARRAARRRRRRARRARARRRRRARAAARARRARRRRAAAARARRRARRRARRAARRRAARRRAARRAARAAAAARRRRAARRRRRAARRRARARRRARRRAAARAARRARRRARARRARAAAAARAARRARRRRRAARRRRRRRRARARAARRRARRRRARAAAAARRRRRARRRRRRARAAARARRAARARAARRRAAARRRRRRAARARARRARARRARARAAARRRRARARRARRARRARARRARRARRRRAAARRARAARRAAARARAARAARRRRRRRARARRARARRRARARRRARRRRRAARRARRARARRRAAARARAAARARARRRARAARRAAARAARRARRARRRARRARRAARRRAAAAARRAARRARRRRAARARARARAARRRRAARRAARRRARRAAAARRRRARARAAAARRRRAAAARAAARRARRRARRAAAAAAARARAARAAARAARRRARAAARRARRRRRAARAARARRRRARRRARRRAAARRRARRARRRAARRRRRRRRRRAAAARRRARRRAAARRAARAARRRRRRRARARRRARRRRAAARAARRAARAAARARARRARRRARRARRAAARRRRARRARRRRARAAARAARRRRARRRRRRRRARARARAARRAARAARAARAARRRRRAARRARRARRARRRRARRRARRRRAARRAAARRARARAARAAAAARRRAARAARRRRAARARAARRARRARRRRARARRRRRAAARRAARRAAAARRRAARRARARRARRRAARARAARRARARAAARARAAARRRARAARAARRRARAAARAAAARRRAARRRRRRRARRRARARARARAAARARAAARRRRRARRRRAARRARRARRRRRRAAAAAAARRRRRRARARARRRAARRARARRRRAARAAAARRAAARRRRRRAARRRARRRRAAARARRAARRRAARARARRRRRRAAAARARARARARARRARAARRRRRARRRARAARRAARRAARAARRARAARAARARRAAARRAARRARRRARRARARARARARAAAAARRAAAARRARRRRRAAAARRARRAARRRARARAARRAARRRRRRAAARAARARRARRRRARRRAARRAAAARARRAAARRRARARRRARRARAARARRARRRARRARRRRAARRAARRARRARRARAARAARRRARARARARRAARRARAARRAAARARRRARARRRRARARARRARAAAAARRAARRRAAAARRRARRRARAAAARRRARAARRRRARRRARARARRRRRRRAARRRRAAARRAARAARAAARRRRARAARARRRRRRRRRARRARRRRARRRAAARARRRARAAAAAAARRRARARARAARARAAARRRARRRRARRRAARARAAARRRAAARRRRAAAARAARRARRAAARRRRRRRRARARARARAAAARAAAAARRRRRAARAARARARRRRAAARAAAARAAARRRARRRRAAARRAARRARAAARARRRARRRRRAAARRRRRRAARARARARRARARARRRARARRAARRRAAARRRRRAARRRRRRRRRARRARRAARRARAAAAARRARRARRAARARRARRARAAARRRAAAAAARARAARARARRRARRAARARRAARRRAARARRAARRAAARRAAAAAARRRRAAAARRRAARARRRARRRRRARRRARRARAAARRAARAARRRRARARRRRRRRRAAARRRAARRRAARRARRRRRRRAAARAAAARRAARAARRRRARARRRARAARRRAAARAARRARARRRARAAARARRRRRRRRRARRARARAARRRRRARARRRRRRARRRRRAAARARRARRARRRRRAAARRRAAARRRAARRRAAARARAAAAAAARAAAARRARRAARRARARAARARRRARRAAAAAAARRRARRARRAARRAARARRRRARARRAARRARAARRAARRRRARRAAARARAAARRRRRARRRRRAAAAARAARRARAARAARRARRAAAARARRAAARRRRRARAAARRARRRRRRAARAAARRAAARRARARRARARRARRRARAARAAAAAARRRARRARRRARRRRRRAARARAAAAAARRARARRARRARAARRARAAARRARARARRARRARARARAAAARRRRRRRRRARRAAAARARRAARARRRARRRARRRARAARAARRAARRRRAARRRRRARRRRRRAAR"
      in
      it "should scope generated module applications as pinned Agda does"
        (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"0334355722ea0871266f1784de80b73e"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "S%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
