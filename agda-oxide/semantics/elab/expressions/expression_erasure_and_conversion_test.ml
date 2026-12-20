let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should check early type operands at their declared quantities" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let source second =
        {|
postulate
  app : (@0 A : Set) (|} ^ second
        ^ {|B : Set) → (A → B) → A → B
test : (@0 R : Set) → R → R
test R = app R R (λ x → x)
|}
      in
      accepts ~options (source "@0 ");
      rejects ~options (source "") "[VariableIsErased]");
  it "should resolve local interval applications from a later operand"
    (fun () ->
      let context path =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical

Both : Set → Set → Set
Both A B = A → B

module _ {D : Set} {a b : D} (P : D → Set) (x : P a) (y : P b)
         (tag : |}
        ^ path ^ " → Set) where\n"
      in
      let law endpoints path =
        context path
        ^ {|  use : ((p : a ≡ b) → Set) → Set₁
  use R = (p : a ≡ b) → R p → Set

  example : Set₁
  example = use Law
    where
    Law = λ p → Both (PathP (λ i → P (p i)) |}
        ^ endpoints ^ ") (tag p)\n"
      in
      accepts ~bare:true (law "x y" "a ≡ b");
      rejects ~bare:true (law "x y" "b ≡ a") "!=<";
      rejects ~bare:true (law "y y" "a ≡ b") "!=<";
      rejects ~bare:true (law "x x" "a ≡ b") "!=<";
      rejects ~bare:true (law "_ y" "a ≡ b") "unsolved metavariable";
      (* Outside the local block, Agda leaves the type of Law open. *)
      rejects ~bare:true
        (context "a ≡ b"
       ^ {|  Law = λ p → Both (PathP (λ i → P (p i)) x y) (tag p)
  check : (p : a ≡ b) → Law p → PathP (λ i → P (p i)) x y → tag p
  check p f = f
|}
        )
        "!=<");
  it "should enforce arrow and lambda relevance under both spellings" (fun () ->
      accepts ~options:"{-# OPTIONS -Werror #-}\n"
        "f : @irr ℕ → (@irrelevant y : ℕ) → ℕ\nf = λ (@irr x) y → 0\n";
      rejects "f : @irr ℕ → ℕ\nf x = x\n" "irrelevant";
      List.iter
        (fun binder ->
          rejects
            ("f : ℕ → ℕ\nf = λ " ^ binder ^ " → 0\n")
            "[WrongIrrelevanceInLambda]")
        [ ".x"; "(@irr x)"; "(@irrelevant x)" ]);
  it "should keep erased variables out of run-time code as the model does"
    (fun () ->
      (* [Quantities] in context.agda (decision 0526): run-time code uses
         only run-time variables, while types, erased arguments, and erased
         bindings may use any. Pinned Agda 2.8.0 gives the same answers. *)
      let options = "{-# OPTIONS --erasure #-}\n" in
      let ignore_erased = "g : @0 ℕ → ℕ\ng x = 0\n" in
      let secret = "@0 secret : ℕ\nsecret = 3\n" in
      accepts ~options
        (ignore_erased ^ secret
       ^ {|
id′ : (@0 A : Set) → A → A
id′ A x = x

use : @0 ℕ → ℕ
use n = g n

bound : ℕ → ℕ
bound n = let @0 m : ℕ
              m = suc n
          in n

same : (@0 n : ℕ) → n ≡ secret → ℕ
same n p = 0
|}
        );
      rejects ~options "f : @0 ℕ → ℕ\nf x = x\n" "[VariableIsErased]";
      rejects ~options "h : ℕ → ℕ\nh x = x\n\nuse : @0 ℕ → ℕ\nuse n = h n\n"
        "[VariableIsErased]";
      (* Agda reports [VariableIsErased] for the let-bound name. *)
      rejects ~options
        "bound : ℕ → ℕ\n\
         bound n = let @0 m : ℕ\n\
        \              m = suc n\n\
        \          in m\n"
        "is declared erased, so it cannot be used here";
      rejects ~options
        (secret ^ "leak : ℕ\nleak = secret\n")
        "[DefinitionIsErased]";
      rejects ~options "k : @0 ℕ → ℕ\nk zero = 0\nk (suc n) = 1\n"
        "[SplitError.ErasedDatatype");
  it "should wait for a record family before splitting a field in a clause"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      accepts ~options
        {|
open import Agda.Builtin.Sigma

apply : {P : ℕ → Set} → (Σ ℕ P → ℕ) → Σ ℕ P → ℕ
apply f pair = f pair

witness : Σ ℕ (λ n → n ≡ zero)
witness = zero , refl

result : ℕ
result = (apply (λ { (_ , refl) → 1 })) witness

test : result ≡ 1
test = refl
|};
      rejects ~options
        {|
open import Agda.Builtin.Sigma

apply : {P : ℕ → Set} → (Σ ℕ P → ℕ) → ((n : ℕ) → P n) → ℕ
apply f h = f (0 , h 0)

result : ℕ
result = (apply (λ { (_ , refl) → 1 })) (λ n → refl {x = n})
|}
        "cannot eliminate the reflexive equation";
      let prefix =
        {|
open import Agda.Builtin.Sigma

apply : {A : Set} → (Σ ℕ (λ _ → A) → ℕ) → A → ℕ
apply f x = f (0 , x)

result : ℕ
result = (apply (λ { (_ , true) → 1|}
      in
      let both = prefix ^ " ; (_ , false) → 2 })) " in
      accepts ~options (both ^ "false\ntest : result ≡ 2\ntest = refl\n");
      rejects ~options (prefix ^ " })) true\n") "incomplete pattern matching";
      rejects ~options
        (prefix ^ " ; (_ , false) → true })) true\n")
        "Bool !=< Nat";
      rejects ~options (both ^ "_\n") "cannot match on a value");
  it "should check erased pattern lambdas only in erased contexts" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let definition = "f : @0 ℕ → ℕ\nf = λ @0 { n → n }\n" in
      accepts ~options ("@0 " ^ definition);
      accepts ~options "@0 f : ℕ → ℕ\nf = λ @erased where\n  n → n\n";
      accepts ~options
        "use : @0 (ℕ → ℕ) → ℕ\nuse _ = 0\nx : ℕ\nx = use (λ @0 { n → n })\n";
      rejects ~options definition "[LambdaIsErased]";
      rejects ~options "f : ℕ → ℕ\nf = λ @0 @0 { n → n }\n" "[LambdaIsErased]";
      rejects "f : ⊥ → ℕ\nf = λ @0 ()\n" "[AttributeKindNotEnabled]";
      rejects ~options "f : ℕ → ℕ\nf = λ @erased where\n  n → 0\n"
        "[LambdaIsErased]";
      rejects ~options "@0 f : ℕ → ℕ\nf = λ @0 { n → true }\n" "Bool !=< Nat";
      rejects "f : ℕ → ℕ\nf = λ @0 { n → n }\n" "[AttributeKindNotEnabled]");
  it "should check erased domains and binder types in compile-time mode"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      accepts ~options
        {|
arrow : @0 ℕ → ℕ
arrow _ = 0

pi : (@0 A : Set) → (@0 a : A) → Set
pi A a = ℕ

annotated : (@0 A : Set) → ((A → ℕ) → ℕ) → ℕ
annotated A k = k (λ (x : A) → 0)

kept : ((@0 n : ℕ) → ℕ) → ℕ
kept k = k 3

constant : ℕ
constant = kept (λ n → 0)

inferred : ℕ
inferred = (λ (@0 n : ℕ) → 0) 1
|};
      (* The domain of a function type that is not erased is run-time code. *)
      rejects ~options "G : (@0 A : Set) → Set\nG A = A → A\n"
        "[VariableIsErased]";
      rejects ~options
        "h : ((@0 n : ℕ) → ℕ) → ℕ\nh k = k 3\n\nf : ℕ\nf = h (λ n → n)\n"
        "[VariableIsErased]";
      rejects ~options "f : ℕ → ℕ\nf = λ (@0 n) → 0\n" "an erased lambda binder";
      (* [@0 {{A}} → B] takes an erased instance, which instance search can
         use only in compile-time mode. *)
      let choose =
        "choose : (b : Bool) → (@0 {{ b ≡ true }} → ℕ) → (@0 {{ b ≡ false }} → \
         ℕ) → ℕ\n\
         choose true x y = x\n\
         choose false x y = y\n"
      in
      accepts ~options choose;
      rejects ~options
        (choose
       ^ "proof : (b : Bool) → @0 {{ b ≡ true }} → b ≡ true\n\
          proof b {{p}} = p\n")
        "[VariableIsErased]");
  it "should read a hidden domain without a name" (fun () ->
      (* Agda 2.8.0 accepts the same file. *)
      accepts
        "postulate f : {ℕ} → ℕ\n\
         g : {Bool} → Bool\n\
         g {b} = b\n\
         x : ℕ\n\
         x = f {1}\n\
         y : g {true} ≡ true\n\
         y = refl\n");
  it "should require a type for an unused let definition" (fun () ->
      rejects
        {|
id : {A : Set} → A → A
id x = x

unused : ℕ
unused = let functions = id ∷ [] in 0
|}
        "unsolved metavariable");
  it "should reject a character literal beyond the last code point" (fun () ->
      (* Agda 2.8.0: "character literal out of bounds". *)
      let chars = "open import Agda.Builtin.Char\n" in
      accepts (chars ^ "c : Char\nc = '\\1114111'\n");
      rejects
        (chars ^ "c : Char\nc = '\\1114112'\n")
        "character code out of bounds");
  it "should require a conversion before using a negative literal" (fun () ->
      rejects "negative : ℕ\nnegative = -2\n" "need the FROMNEG builtin");
  it "should ignore converters loaded for an unrelated module" (fun () ->
      let modules =
        [
          ( "Conversion",
            {|
module Conversion where
open import Agda.Builtin.Nat using (Nat)
negate : Nat → Nat
negate n = n
{-# BUILTIN FROMNEG negate #-}
|}
          );
          ( "UsesNegative",
            {|
module UsesNegative where
open import Agda.Builtin.Nat using (Nat)
negative : Nat
negative = -2
|}
          );
        ]
      in
      rejects ~modules "import Conversion\nimport UsesNegative\n"
        "need the FROMNEG builtin");
  it "should check the literal argument against the converter's domain"
    (fun () ->
      rejects
        {|
from-negative : Bool → ℕ
from-negative _ = 0
{-# BUILTIN FROMNEG from-negative #-}
negative : ℕ
negative = -2
|}
        "!=<");
  it "should compare values of a record with singleton fields by eta" (fun () ->
      let prefix =
        {|
open import Agda.Builtin.Unit using (⊤)

record Wrapper (A : Set) : Set where
  field
    contents : A
|}
      in
      accepts (prefix ^ "equal : (x y : Wrapper ⊤) → x ≡ y\nequal _ _ = refl\n");
      rejects
        (prefix ^ "bad : (x y : Wrapper ℕ) → x ≡ y\nbad _ _ = refl\n")
        "!=<");
  it "should use singleton domains in a type family stuck on a variable"
    (fun () ->
      let source eta index =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_)

record U : Set where
%s  constructor unit

data L (A : Set) : Set where
  nil : L A
  cons : A → L A → L A

At : {A : Set} → L A → Nat → A → Set
At nil i x = U
At (cons y ys) zero x = x ≡ y
At (cons y ys) (suc i) x = At ys i x

test : (ys : L U) (n : Nat) (x y : U) → At ys n x → At ys %s y
test ys n x y p = p
|}
          eta index
      in
      accepts ~bare:true (source "" "n");
      rejects ~bare:true (source "  no-eta-equality\n" "n") "!=<";
      rejects ~bare:true (source "" "(suc n)") "!=<");
  it "should use the public telescope of a projected opaque family" (fun () ->
      let source eta =
        {|data E : Set where
record U : Set where
|} ^ eta
        ^ {|  constructor tt
record R : Set₁ where field carrier : Set
a : E → E
a ()
b : E → E
b ()
abstract
  hidden : (E → E) → U
  hidden _ = tt
opaque
  family : U → R
  family _ = record { carrier = U }
cast : R.carrier (family (hidden a)) → R.carrier (family (hidden b))
cast x = x
|}
      in
      accepts ~bare:true (source "");
      rejects ~bare:true (source "  no-eta-equality\n") "!=<");
  it "should compare arguments after projecting a local relation" (fun () ->
      let source eta receiver =
        "record U : Set where\n" ^ eta
        ^ {|  constructor unit
record R (A : Set) : Set₁ where
  no-eta-equality
  field
    Rel : A → A → Set
    refl : (x : A) → Rel x x
record W (A : Set) : Set₁ where
  no-eta-equality
  field get other : R A
law : (e f : U → W U) (x y : U) → R.Rel (W.get (e unit)) x y
law e f x y = R.refl (|}
        ^ receiver ^ ") x\n"
      in
      let receiver = "W.get (e unit)" in
      accepts ~bare:true (source "" receiver);
      rejects ~bare:true (source "  no-eta-equality\n" receiver) "!=<";
      rejects ~bare:true (source "" "W.get (f unit)") "!=<";
      rejects ~bare:true (source "" "W.other (e unit)") "!=<");
  it "should compare applications of one head at its argument types" (fun () ->
      (* As upstream's [compareElims]: arguments of type ⊤ are equal by
         eta, so the applications are equal too. *)
      let prefix =
        {|
open import Agda.Builtin.Unit using (⊤)

T : Bool → Set
T true = ⊤
T false = ⊤

postulate
  P : ⊤ → ⊤ → Set
  h : ⊤ → ℕ
|}
      in
      accepts
        (prefix
       ^ {|
same : (g : ⊤ → Bool) (y z : ⊤) → g y ≡ g z
same g y z = refl

refined : (d : Bool) (g : T d → Bool) (y z : T d) → g y ≡ g z
refined true g y z = refl
refined false g y z = refl

defined : (y z : ⊤) → P y z ≡ P z y
defined y z = refl

postulated : (y z : ⊤) → suc (h y) ≡ suc (h z)
postulated y z = refl

erased : (g : .ℕ → Bool) → g 0 ≡ g 1
erased g = refl
|}
        );
      List.iter
        (fun body -> rejects (prefix ^ body) "!=<")
        [
          {|
bad : (g : Bool → Bool) (y z : Bool) → g y ≡ g z
bad g y z = refl
|};
          {|
bad : (g : ⊤ → Bool → Bool) (y : ⊤) → g y true ≡ g y false
bad g y = refl
|};
          {|
postulate Q : Bool → Set
bad : Q true ≡ Q false
bad = refl
|};
        ]);
  it "should compare functions and records by eta at their types" (fun () ->
      (* As upstream's [compareTerm]: at a function type, two values are
         compared applied to a fresh variable, and at a record type with
         eta, a constructor and a neutral value are compared by fields.
         The fields and the variables of type ⊤ are then equal. *)
      let prefix =
        {|
open import Agda.Builtin.Unit using (⊤; tt)

record R : Set where
  constructor mk
  field
    a : Bool
    b : ⊤
open R

record Pair (A : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : ⊤
open Pair

record Dependent : Set₁ where
  constructor mkD
  field
    T : Set
    t : T
    u : ⊤
open Dependent
|}
      in
      accepts
        (prefix
       ^ {|
under : (g : ⊤ → Bool) → (λ (y : ⊤) (z : ⊤) → g y) ≡ (λ y z → g z)
under g = refl

bound : (y z : ⊤) → (λ (h : ⊤ → Bool) → h y) ≡ (λ h → h z)
bound y z = refl

fields : (g : R → Bool) (r : R) (u : ⊤) → g r ≡ g (mk (a r) u)
fields g r u = refl

reversed : (g : R → Bool) (r : R) (u : ⊤) → g (mk (a r) u) ≡ g r
reversed g r u = refl

nested : (g : (Bool → Pair Bool) → Bool) (f : Bool → Pair Bool) →
         g f ≡ g (λ x → fst (f x) , tt)
nested g f = refl

dependent : (g : Dependent → Bool) (d : Dependent) (v : ⊤) →
            g d ≡ g (mkD (T d) (t d) v)
dependent g d v = refl
|}
        );
      List.iter
        (fun body -> rejects (prefix ^ body) "!=<")
        [
          {|
bad : (g : Bool → Bool) → (λ (y : Bool) (z : Bool) → g y) ≡ (λ y z → g z)
bad g = refl
|};
          {|
bad : (g : R → Bool) (r : R) (u : ⊤) → g r ≡ g (mk true u)
bad g r u = refl
|};
          {|
record S : Set where
  no-eta-equality
  constructor mkS
  field
    a : Bool
    b : ⊤
open S

bad : (g : S → Bool) (s : S) (u : ⊤) → g s ≡ g (mkS (a s) u)
bad g s u = refl
|};
        ]);
  it "should retry a postponed equation at its head's type" (fun () ->
      (* [H _n y ≡ H _n z] waits for [_n]. Once [fix] solves it, the
         equation is [g y = g z], and upstream compares [y] and [z] at
         [g]'s domain. *)
      let program domain =
        Printf.sprintf
          {|
open import Agda.Builtin.Unit using (⊤)

postulate g : %s → Bool

H : ℕ → %s → Bool
H zero t = g t
H (suc n) t = g t

record Box (y z : %s) : Set where
  field
    n : ℕ
    eq : H n y ≡ H n z
    fix : n ≡ zero

test : (y z : %s) → Box y z
test y z = record { n = _ ; eq = refl ; fix = refl }
|}
          domain domain domain domain
      in
      accepts (program "⊤");
      rejects (program "Bool") "!=<");
  it "should compare proofs of a proposition as equal" (fun () ->
      (* Upstream's [compareIrrelevant]: any two proofs agree, and a
         metavariable among them is solved when it can be. *)
      let options = "{-# OPTIONS --prop #-}\n" in
      accepts ~options
        {|
record Box (A : Prop) (x : A) : Set where
  constructor box

postulate
  P : Prop
  p1 p2 : P

foo : {c : P} → Box P c → Set₁
foo _ = Set

solved : Box P p1 → Set₁
solved b = foo b

given : Box P p1 → Set₁
given b = foo {p2} b

boxes : Box P p1 ≡ Box P p2
boxes = refl
|};
      rejects ~options
        {|
record Box (A : Set) (x : A) : Set where
  constructor box

bad : Box Bool true ≡ Box Bool false
bad = refl
|}
        "!=<");
  it "should scope shared binder types outside the whole typed group" (fun () ->
      accepts
        {|
A : Set
A = ℕ

select : (A {hidden} ⦃ named ⦄ last : A) → ℕ
select A {hidden} ⦃ named ⦄ last = hidden

select-works : select 1 {2} ⦃ 3 ⦄ 4 ≡ 2
select-works = refl

select-lambda : ℕ → {hidden : ℕ} → ℕ
select-lambda = λ (A {hidden} : A) → hidden

select-lambda-works : select-lambda 1 {2} ≡ 2
select-lambda-works = refl

module Scoped (A {hidden} : A) where
  result : ℕ
  result = hidden
|};
      rejects "postulate\n  wrong : (B {x} : B) → Set\n" "not in scope: B");
  it "should infer an addend when clauses return a variable or a constructor"
    (fun () ->
      accepts
        {|
left-addend : ∀ {m} n → m + n ≡ m + n → ℕ
left-addend {m} n _ = m

infer-left-addend : ∀ m n → m + n ≡ m + n → ℕ
infer-left-addend m n equality = left-addend n equality

computed : infer-left-addend 3 5 refl ≡ 3
computed = refl
|});
  it "should infer a successor addend through a known sum result" (fun () ->
      let prefix =
        {|
left-addend : ∀ {m} n → m + n ≡ m + n → ℕ
left-addend {m} n _ = m
|}
      in
      accepts
        (prefix
       ^ {|
successor-addend : ∀ m n → suc (m + n) ≡ suc (m + n) → ℕ
successor-addend m n p = left-addend n p

literal-addend : ∀ n → suc (suc n) ≡ suc (suc n) → ℕ
literal-addend n p = left-addend n p

test-successor : successor-addend 1 5 refl ≡ 2
test-successor = refl

test-literal : literal-addend 5 refl ≡ 2
test-literal = refl
|}
        );
      rejects
        (prefix
       ^ {|
different-tail : ∀ m n → suc (m + n) ≡ suc (m + n) → ℕ
different-tail m n p = left-addend m p
|}
        )
        (* As pinned Agda 2.8.0, inverting [_+_] reaches [m != n]. *)
        "!=<");
  it "should elaborate let declarations between function binders" (fun () ->
      let prefix =
        {|
open import Agda.Builtin.Sigma

pair : ℕ → Σ ℕ (λ _ → ℕ)
pair n = n , suc n

project : ∀ n (let (a , b) = pair n) (p : a ≡ n) → b ≡ suc n
project n p = refl

again : (let A = ℕ) → A → A
again x = x

normal : (let A = ℕ in A) → ℕ
normal x = x
|}
      in
      accepts (prefix ^ "closed : project 2 refl ≡ refl\nclosed = refl\n");
      rejects (prefix ^ "outside : ℕ\noutside = b\n") "not in scope: b");
  it "should scope an opening in a function telescope over later binders"
    (fun () ->
      let prefix =
        {|
module Family (A : Set) where
  Carrier : Set
  Carrier = A

local-opening : ∀ (A : Set) (open Family A using (Carrier)) (x : Carrier) → Carrier
local-opening A x = x

head-opening : (open Family ℕ renaming (Carrier to Here)) → Here → Here
head-opening x = x
|}
      in
      accepts
        (prefix
       ^ "computed : local-opening ℕ 3 ≡ head-opening 3\ncomputed = refl\n");
      rejects
        (prefix ^ "outside : Carrier → Carrier\noutside x = x\n")
        "not in scope: Carrier")
