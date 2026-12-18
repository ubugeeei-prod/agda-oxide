let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should exclude fields only for a matching function constraint" (fun () ->
      let st = Term.create () and var i = Term.VRigid (i, []) in
      let m = Term.fresh_meta st and other = Term.fresh_meta st in
      let args = Term.spine_of [ var 0 ] in
      let flex = Term.VFlex (m, args) in
      let pi =
        Term.VPi (Term.explicit "x", var 0, { env = []; body = Term.Var 0 })
      in
      Unify.postpone st Unify.Solve 2 flex pi;
      let q = List.hd st.postponed in
      let check expected level id args =
        Test.assert_eq ~expected (Instances.function_parameter st level id args)
      in
      check true 2 m args;
      check false 3 m args;
      check false 2 other args;
      check false 2 m (Term.spine_of [ var 1 ]);
      st.postponed <- [ { q with left = pi; right = flex } ];
      check true 2 m args;
      st.postponed <- [ { q with guarded = true } ];
      check false 2 m args;
      st.postponed <- [ { q with right = var 0 } ];
      check false 2 m args);
  it "should exclude ordinary composition when a path depends on its input"
    (fun () ->
      let source instance =
        {|{-# OPTIONS --erased-cubical --erasure #-}
open import Agda.Builtin.Cubical.Path using (_≡_)
Id : {A : Set} → A → A → Set
Id {A} x y = (z : A) → z ≡ x → z ≡ y
record Comp {ℓ} {A : Set ℓ} (R : A → A → Set) : Set ℓ where
  field comp : {x y z : A} → R x y → R y z → R x z
open Comp ⦃ ... ⦄
instance
  funComp : Comp {A = Set} (λ X Y → X → Y)
  funComp .comp f g a = g (f a)
|}
        ^ instance
        ^ {|
left : {A : Set} {x y : A} (p : Id x y) → comp (λ z q → q) p ≡ p
left p i = p
|}
      in
      accepts ~bare:true
        (source
           {|  idComp : {A : Set} → Comp {A = A} Id
  idComp .comp f g a p = g a (f a p)
|});
      rejects ~bare:true (source "") "No instance");
  it "should reject a conflicting datatype head at a known family argument"
    (fun () ->
      let prefix =
        {|
record Raw (M : Set → Set) : Set₁ where
  field
    pure : ∀ {A} → A → M A
open Raw ⦃ … ⦄
postulate
  T : Set → Set
  A : Set
module _ (Z : Set) where
  record Id (X : Set) : Set where
    field val : X
  instance
    postulate
      bad : Raw Id
|}
      in
      let global names =
        prefix ^ "      " ^ names
        ^ {| : Raw T
  test : A → T A
  test x = pure x
|}
      in
      accepts ~bare:true (global "good");
      accepts ~bare:true
        (prefix
       ^ {|
  test : {M : Set → Set} → ⦃ good : Raw M ⦄ → {A : Set} → A → M A
  test x = pure x
|}
        );
      rejects ~bare:true (global "good another") "Resolve instance argument");
  it "should resolve earlier projected domains before applying a nested carrier"
    (fun () ->
      let source arg =
        {|module agen where
data A : Set where a : A
record View (X : Set₁) : Set₁ where
  field El : X → Set
instance
  self : View Set
  self .View.El X = X
postulate P : A → Set
postulate All : {X : Set₁} {{v : View X}} (x : X) → (View.El v x → Set) → Set
T : Set
T = All A λ x → All (A → A) λ f → P (f |}
        ^ arg ^ ")\n"
      in
      accepts ~bare:true (source "x");
      rejects ~bare:true (source "A") "Set !=< A");
  it "should defer witness choice until the indexed operand is checked"
    (fun () ->
      let prelude =
        {|{-# OPTIONS --safe #-}
module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
Fn : Bool → Set → Set
Fn true X = X → X
Fn false X = X

record C (b : Bool) (F X : Set) : Set where
  field _#_ : F → Fn b X
open C ⦃ ... ⦄ using (_#_)
|}
      in
      let source witnesses arg =
        prelude ^ "test : {F X Y : Set} → " ^ witnesses ^ " → F → " ^ arg
        ^ " → " ^ arg ^ "\ntest f x = f # x\n"
      in
      let both = "⦃ C true F X ⦄ → ⦃ C true F Y ⦄" in
      accepts ~bare:true (source both "X");
      accepts ~bare:true (source both "Y");
      rejects ~bare:true (source both "F") "No instance of type C";
      rejects ~bare:true
        (source "⦃ C true F X ⦄ → ⦃ C false F Y ⦄" "F")
        "is not a function type";
      rejects ~bare:true
        (source "⦃ c : C true F X ⦄ → ⦃ d : {b : Bool} → C b F Y ⦄" "F")
        "is not a function type";
      let nested witness =
        prelude
        ^ {|
open import Agda.Builtin.Sigma using (Σ; _,_)
record Carrier (A : Set) : Set₁ where
  field El : A → Set
open Carrier ⦃ ... ⦄ using (El)

module _ {A F Y : Set} ⦃ c : Carrier A ⦄ (a : A) (P : El a → Set)
  ⦃ d : C true F (El a) ⦄ |}
        ^ witness
        ^ {| where
  test : Set
  test = Σ (Σ F λ _ → El a) λ (f , x) → P (f # x)
|}
      in
      accepts ~bare:true (nested "");
      accepts ~bare:true (nested "⦃ e : C true F Y ⦄");
      rejects ~bare:true
        (nested "⦃ e : C true F (El a) ⦄")
        "Resolve instance argument");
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
  it
    "should exclude instance candidates that cannot build an overloaded \
     argument" (fun () ->
      let source =
        {|
data Box (A : Set) : Set where
  wrap : A → Box A
data Envelope (A : Set) : Set where
  wrap : A → Envelope A
data Tag (A : Set) : Set where
  tag : A → Tag A
record Reader (F : Set → Set) : Set₁ where
  field
    read : F ℕ → ℕ
open Reader ⦃...⦄ using (read)

instance
  tagReader : Reader Tag
  tagReader .Reader.read (tag x) = x
|}
      in
      let box =
        {|
instance
  boxReader : Reader Box
  boxReader .Reader.read (wrap x) = x
|}
      in
      let envelope =
        {|
instance
  envelopeReader : Reader Envelope
  envelopeReader .Reader.read (wrap x) = x
|}
      in
      let law = "\nlaw : read (wrap 1) ≡ 1\nlaw = refl\n" in
      accepts (source ^ box ^ law);
      rejects (source ^ law) "No instance of type Reader";
      rejects
        (source ^ box ^ envelope ^ law)
        "candidates boxReader, envelopeReader");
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
  in

  let successor =
    {|
instance
  next : {n : ℕ} → Witness (suc n)
  next {n} = record { amount = n }
|}
  in
  it "should recover hidden parameters from the requested record index"
    (fun () ->
      accepts
        (witness ^ successor
       ^ {|
direct : value 3 ≡ 2
direct = refl

with-argument : use 3 4 ≡ 6
with-argument = refl
|}
        );
      rejects
        (witness ^ successor ^ "impossible : ℕ\nimpossible = value 0\n")
        "No instance of type");
  it "should use a named where instance only within its clause" (fun () ->
      let local =
        {|
read : ℕ → ℕ
read n = value n
  where instance
    exact : Witness n
    exact = record { amount = n }
    other : Witness (suc n)
    other = record { amount = 0 }

following : read 4 ≡ 4
following = refl
|}
      in
      accepts (witness ^ local);
      rejects
        (witness ^ local ^ "outside : ℕ\noutside = value 4\n")
        "No instance of type");
  it
    "should register typed and inferred anonymous local instances independently"
    (fun () ->
      accepts
        (witness
       ^ {|
seed : (n : ℕ) → Witness (suc n)
seed n = record { amount = suc n }

read : (n : ℕ) → ℕ
read n = value n + value (suc n)
  where instance
    _ : Witness n
    _ = record { amount = n }
    _ = seed n

law : read 4 ≡ 9
law = refl
|}
        );
      rejects
        (witness
       ^ {|
seed : (n : ℕ) → Witness 0
seed n = record { amount = n }

bad : ℕ
bad = value 0
  where instance
    _ = seed 0
    _ = seed 1
|}
        )
        "Resolve instance argument");
  it "should finish eta expansion or reject unresolved instance bodies"
    (fun () ->
      let unit =
        {|
open import Agda.Builtin.Unit using (⊤)
record Ready (n : ℕ) : Set where
  field
    evidence : ⊤

instance
  ready : {n : ℕ} → Ready (suc n)
  ready = _

check : (n : ℕ) → .{{Ready n}} → ℕ
check n = n

test : check 2 ≡ 2
test = refl
|}
      in
      accepts unit;
      rejects (unit ^ "bad : ℕ\nbad = check 0\n") "No instance of type";
      rejects
        (witness ^ "instance\n  bad : Witness 0\n  bad = _\n")
        "unsolved metavariable";
      rejects
        (witness ^ "instance\n  missing : Witness 0\n")
        "missing definition of missing");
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
  it "should use checked local evidence for an irrelevant instance argument"
    (fun () ->
      accepts
        (witness ^ successor
       ^ {|
check : (n : ℕ) → .{{Witness n}} → ℕ
check n = n

relay : (n : ℕ) → .{{local : Witness (suc n)}} → ℕ
relay n = check (suc n)

computed : relay 4 ≡ 5
computed = refl
|}
        );
      rejects
        (witness ^ successor
       ^ {|
relay : .{{local : Witness 2}} → ℕ
relay = value 0
|})
        "No instance of type");
  it "should check later operands before asking for erased evidence" (fun () ->
      let prefix =
        witness ^ successor
        ^ {|
data Tagged (n : ℕ) : Set where
  tagged : Tagged n

read-tag : ∀ {n} → .{{Witness n}} → Tagged n → ℕ
read-tag {n} _ = n

make-tag : ∀ {n} → .{{Witness n}} → Tagged n
make-tag = tagged
|}
      in
      accepts
        (prefix
       ^ {|
read-local : ∀ n → .{{Witness n}} → ℕ
read-local n = read-tag (tagged {n})

make-local : ∀ n → .{{Witness n}} → Tagged n
make-local n = make-tag

computed : read-local 3 ≡ 3
computed = refl
|}
        );
      rejects
        (prefix ^ "missing : ℕ\nmissing = read-tag (tagged {0})\n")
        "No instance of type";
      rejects
        (prefix ^ "missing : Tagged 0\nmissing = make-tag\n")
        "No instance of type");
  it
    "should check erased evidence after an enclosing application fixes its \
     index" (fun () ->
      let prefix =
        {|
data Witness (n : ℕ) : Set where witness : Witness n
data Tagged (n : ℕ) : Set where tagged : Tagged n

supply : ∀ {n} → .{{Witness n}} → Tagged n
supply = tagged

combine : ∀ {n} → Tagged n → Tagged n → ℕ
combine {n} _ _ = n
|}
      in
      accepts
        (prefix
       ^ {|
relay : ∀ n → .{{Witness n}} → .{{Witness (suc n)}} → ℕ
relay n = combine supply (tagged {n})

computed : relay 3 {{witness}} {{witness}} ≡ 3
computed = refl
|}
        );
      accepts
        (prefix
       ^ {|
relay : ∀ n → .{{Witness (suc n)}} → ℕ
relay n = combine supply (tagged {n})
  where instance
    exact : Witness n
    exact = witness

computed : relay 3 {{witness}} ≡ 3
computed = refl
|}
        );
      rejects
        (prefix
       ^ {|
relay : ∀ n → .{{Witness (suc n)}} → ℕ
relay n = combine supply (tagged {n})
|}
        )
        "No instance of type Witness");
  it "should check the prerequisites of a parameterized local instance"
    (fun () ->
      let prefix =
        {|
data Raw (m : ℕ) : Set where raw : Raw m
data Derived (n : ℕ) : Set where derived : Derived n

derive : ∀ n {m} → .{{_ : Raw m}} → Derived n
derive n = derived

read-derived : ∀ n → .{{_ : Derived n}} → ℕ
read-derived n = n
|}
      in
      let body = "  where instance _ = derive n\n" in
      rejects
        (prefix ^ "run : ℕ → ℕ\nrun n = read-derived n\n" ^ body)
        "No instance of type Raw";
      (* Any candidate serves an irrelevant goal, as in Agda's
         [dropSameCandidates]. *)
      accepts
        (prefix
       ^ "run : ∀ n m → .{{_ : Raw m}} → .{{_ : Raw (suc m)}} → ℕ\n\
          run n m = read-derived n\n" ^ body);
      rejects
        (prefix
       ^ {|
cycle : ℕ → ℕ
cycle n = read-derived n
  where
  instance
    wants-raw : .{{_ : Raw n}} → Derived n
    wants-raw = derived
    wants-derived : .{{_ : Derived n}} → Raw n
    wants-derived = raw
|}
        )
        "instance search depth exhausted");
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
        "No instance of type");
  it "should reject competing candidates before assigning their parameters"
    (fun () ->
      rejects
        (witness ^ successor
       ^ {|
instance
  alternative : Witness 3
  alternative = record { amount = 9 }
test : ℕ
test = value 3
|}
        )
        "Resolve instance argument");
  it "should require erased evidence after the result determines the index"
    (fun () ->
      rejects
        {|
data Permit (n : ℕ) : Set where permit : Permit n
data Box (n : ℕ) : Set where box : Box n
data Holds (sum divisor : ℕ) : Set where witness : Holds sum divisor

left : {m : ℕ} (n : ℕ) {d : ℕ} .{{_ : Permit d}} → Box d → Holds (m + n) d
left n _ = witness

module _ (commute : (m n : ℕ) → m + n ≡ n + m) where
  right : (m : ℕ) {n d : ℕ} → Box d → Holds (m + n) d
  right m {n} rewrite commute m n = left {n} m
|}
        "No instance of type Permit")
