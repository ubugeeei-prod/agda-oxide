let equal_int, failf = Test.(equal_int, failf)
let accepts, check, rejects = Source_cases.(accepts, check, rejects)

let register it =
  it "should allow a prefix of the same precedence after binding syntax"
    (fun () ->
      let source level =
        {|
module test where
open import Agda.Builtin.Nat
postulate
  _∈_ : Nat → Nat → Set
  _⋈_ : Nat → Nat → Nat
  ⟦_⟧f_ : Nat → Nat → Set
  With : Nat → (Nat → Set) → Set
syntax With g (λ r → T) = r ∈ g ⇒ T
infix |}
        ^ level
        ^ {| ⟦_⟧f_
infix 3 _⋈_
postulate
  test : ∀ (g a b : Nat) → r ∈ g ⇒ ⟦ a ⋈ b ⟧f r
|}
      in
      accepts ~bare:true (source "20");
      accepts ~bare:true (source "30");
      rejects ~bare:true (source "10")
        "could not parse this operator application");
  it "should recover a longer section starting with a complete name" (fun () ->
      let source result =
        {|
⟦_⟧ : ℕ → ℕ
⟦ n ⟧ = suc n
⟦_⟧_↘_ : ℕ → ℕ → ℕ → ℕ
⟦ n ⟧ m ↘ k = n + m + k
short : ⟦_⟧ 2 ≡ 3
short = refl
partial : ℕ → ℕ
partial = ⟦_⟧ 2 ↘ 3
law : partial 4 ≡ |}
        ^ result ^ "\nlaw = refl\n"
      in
      accepts (source "9");
      rejects (source "8") "!=<");
  it "should open the last hole of a qualified joined suffix" (fun () ->
      let source ending =
        {|
module Test where
open import Agda.Builtin.Nat using (Nat; zero)
module G where
  postulate ⟦_⟧_⊢_®_ : Nat → Nat → Nat → Nat → Set

test : Nat → Nat → Nat → Set
test = G.⟦ zero |}
        ^ ending ^ "\n"
      in
      accepts ~bare:true (source "⟧_⊢_®_");
      rejects ~bare:true (source "⟧_®_⊢_") "could not parse");
  it "should recover an operator sharing a constructor name from a joined tail"
    (fun () ->
      let source =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
infix 4 unbox∙_,_↘_
data unbox∙_,_↘_ : Nat → Nat → Nat → Set where
  unbox∙ : ∀ n → unbox∙ n , n ↘ n

test : Nat → Set
test = unbox∙ zero ,_↘ zero
proof : test zero
proof = unbox∙ zero
|}
      in
      accepts ~bare:true source;
      rejects ~bare:true
        (source ^ "bad : Nat → Set\nbad = unbox∙ zero ,_↘\n")
        "could not parse");
  it "should recover a multipart opening shadowed by a local argument"
    (fun () ->
      let source =
        {|
open import Agda.Builtin.Nat using (Nat; zero)

infix 4 _⊢s_≈_∶_
postulate
  _⊢s_≈_∶_ : Nat → Nat → Nat → Nat → Set

test : Nat → Set
test ⊢s = zero ⊢s zero ≈ zero ∶ zero
identity : Nat → Nat
identity ⊢s = ⊢s
|}
      in
      accepts ~bare:true source;
      rejects ~bare:true
        (source ^ "bad : Nat → Set\nbad ⊢s = zero ⊢s zero ≈ zero\n")
        "could not parse");
  let map =
    "map : {A B : Set} → (A → B) → List A → List B\n\
     map f [] = []\n\
     map f (x ∷ xs) = f x ∷ map f xs\n"
  in
  (* Positions inside a long chain come from the operand that went wrong,
   however deeply the chain nests. *)
  it "should ensure that errors in operator chains point at their operand"
    (fun () ->
      let chain =
        String.concat " + " (List.init 300 (fun index -> string_of_int index))
      in
      let at text =
        match check text with
        | Ok _ -> failf "accepted:\n%s" text
        | Error (diagnostic : Check.diagnostic) ->
            (diagnostic.line, diagnostic.column)
      in
      let line, column = at ("a : ℕ\na = " ^ chain ^ " + true + 1\n") in
      equal_int ~expected:8 line;
      equal_int ~expected:(5 + String.length chain + 3) column;
      let line, column = at ("b : ℕ\nb = true + " ^ chain ^ "\n") in
      equal_int ~expected:8 line;
      equal_int ~expected:5 column);
  it "should ensure that fixities decide how operators group" (fun () ->
      accepts
        {|
infixl 6 _⊕_
infixl 7 _⊗_
_⊕_ : ℕ → ℕ → ℕ
m ⊕ n = m + n
_⊗_ : ℕ → ℕ → ℕ
m ⊗ n = m * n
a : 1 ⊕ 2 ⊗ 3 ≡ 7
a = refl
b : 2 ⊗ 3 ⊕ 1 ≡ 7
b = refl
|};
      (* A fixity declared after its operator, in the same block, applies. *)
      accepts
        {|
_⊕_ : ℕ → ℕ → ℕ
m ⊕ n = m + n
infixr 5 _⊕_
c : (1 ⊕ 2 ⊕ 3) ≡ 6
c = refl
|});
  it "should ensure that mixfix, prefix, and closed operators resolve"
    (fun () ->
      accepts
        {|
if_then_else_ : {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y
not_ : Bool → Bool
not true = false
not false = true
⟦_⟧ : Bool → ℕ
⟦ b ⟧ = if b then 1 else 0
a : ⟦ not false ⟧ + ⟦ true ⟧ ≡ 2
a = refl
|});
  it "should use the applied module's step around a private infix" (fun () ->
      let source tail =
        {|{-# OPTIONS --safe #-}
module Demo where

open import Agda.Builtin.Nat using (Nat; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

module Reason (k : Nat) where
  infixl 1 start_
  infixl 0 step

  start_ : Nat → Nat
  start_ n = n

  step : Nat → Nat → Nat → Nat
  step n m p = (n * k) + m + p

  syntax step u z v = u ≤ z by v

private
  _≤_ : Nat → Nat → Nat
  x ≤ y = x * y
  _∨_ : Nat → Nat → Nat
  x ∨ y = x + y

result : Nat
result = let open Reason 10 using (start_; step) in |}
        ^ tail ^ "\n"
      in
      let steps = "start 1 ≤ 2 ∨ 3 by 4 ≤ 5 ∨ 6 by 7" in
      let proof n =
        source steps ^ "verify : result ≡ " ^ n ^ "\nverify = refl\n"
      in
      accepts ~bare:true (proof "208");
      rejects ~bare:true (proof "209") "!=<";
      let malformed tail =
        rejects ~bare:true (source tail)
          "could not parse this operator application"
      in
      malformed "start 1 ≤ 2 ∨ 3 by 4 ≤ 5 ∨ 6 by";
      malformed "start 1 ≤ 2 ∨ 3 ∨ 4 by 4";
      malformed "start 1 ≤ 2 ∨ 3");
  it "should recover a unique delimiter that is also a standalone name"
    (fun () ->
      let signature =
        {|for : ℕ
for = 2
infix 10 from_for_
from_for_ : ℕ → ℕ → ℕ
|}
      in
      let prefix = signature ^ "from n for k = k\n" in
      accepts
        (prefix
       ^ {|from_for_step_ : ℕ → ℕ → ℕ → ℕ
from n for k step d = d
one : from 1 for 2 ≡ 2
one = refl
two : from 1 for 2 step 3 ≡ 3
two = refl
three : from for for 3 ≡ 3
three = refl
|}
        );
      accepts
        {|sum : ℕ
sum = 2
syntax choose x y = sum x via y
choose : ℕ → ℕ → ℕ
choose x y = x
proof : sum 1 via 3 ≡ 1
proof = refl
|};
      rejects (signature ^ "from n for k = true\n") "Bool !=< Nat";
      rejects
        (prefix ^ "bad : ℕ\nbad = from 1 for\n")
        "could not parse this operator application";
      rejects (prefix ^ "bad : ℕ\nbad = from 1 for 2 for 3\n") "ambiguous";
      rejects
        (prefix ^ "bad : ℕ\nbad = from for for for for for\n")
        "too many names here are also parts of operators");
  it "should distinguish a local operand from a later delimiter" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source body =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
infix 0 if_then_else_
if_then_else_ : Bool → Nat → Nat → Nat
if true then x else y = x
if false then x else y = y
choose : (Nat → Bool) → Nat → Nat
choose then x = |}
        ^ body ^ "\n"
      in
      let reject text = rejects ~bare:true ~options (source text) in
      accepts ~bare:true ~options
        (source "if then x then x else zero"
        ^ {|proof : choose (λ _ → true) (suc zero) ≡ suc zero
proof = refl
|});
      reject "if then x then true else zero" "Bool !=< Nat";
      reject "if then x then x else" "could not parse this operator application";
      reject "if then x then x then x else zero" "ambiguous";
      reject "if then then then then then else zero"
        "too many names here are also parts of operators");
  it "should recognize required delimiters in nested operators" (fun () ->
      let source =
        {|data Tag : Set where
  low mid high : Tag

infixr 0 pick_low_mid_high_
pick_low_mid_high_ : Tag → ℕ → ℕ → ℕ → ℕ
pick low low x mid y high z = x
pick mid low x mid y high z = y
pick high low x mid y high z = z

nest : Tag → Tag → ℕ
nest a b = pick a low 1 mid pick b low 2 mid 3 high 4 high 5
proof : nest mid high ≡ |}
      in
      accepts (source ^ "4\nproof = refl\n");
      rejects (source ^ "5\nproof = refl\n") "4 ≡ 4 !=< 4 ≡ 5");
  it "should recognize binding heads required by fixed delimiters" (fun () ->
      let source =
        {|
open import Agda.Builtin.Sigma using (Σ; _,_)
infixr -1 pairSyntax allSyntax
pairSyntax : (A : Set) → (A → Set) → Set
pairSyntax = Σ
syntax pairSyntax A (λ x → P) = Σ x ꞉ A , P

Π : Set → Set
Π A = A
allSyntax : (A : Set) → (A → Set) → Set
allSyntax A P = (x : A) → P x
syntax allSyntax A (λ x → P) = Π x ꞉ A , P

fallback : ℕ → ℕ → ℕ → ℕ
fallback x y z = x
syntax fallback x y z = x ꞉ y ↦ z

for : ℕ
for = 2
infix 10 from_for_
from_for_ : ℕ → ℕ → ℕ
from n for k = k
|}
      in
      accepts
        (source
       ^ {|
example : Σ x ꞉ Π ℕ , Σ y ꞉ Π ℕ , Σ z ꞉ Π ℕ , (x + y ≡ z)
example = 1 , 2 , 3 , refl
|}
        );
      rejects
        (source ^ "bad : Σ 1 + 1 ꞉ Π ℕ , Σ y ꞉ Π ℕ , Σ z ꞉ Π ℕ , ℕ\n")
        "a name is expected";
      let tail = "bad : Σ a ꞉ ℕ , Σ b ꞉ ℕ , Σ c ꞉ ℕ , Σ d ꞉ ℕ , Σ e ꞉ ℕ , " in
      rejects (source ^ tail ^ "from 1 for 2 for 3 ≡ 4\n") "ambiguous";
      rejects
        (source ^ tail ^ "from for for for for for ≡ 4\n")
        "too many names here are also parts of operators");
  it "should read operator parts as names in nested binding holes" (fun () ->
      let source =
        {|
open import Agda.Builtin.Sigma using (Σ; _,_)
infixr -1 Sigma
Sigma : (A : Set) → (A → Set) → Set
Sigma = Σ
syntax Sigma A (λ x → B) = Σ x ꞉ A , B

product : (A : Set) → (A → A) → ℕ
product _ _ = 0
syntax product A (λ x → B) = ∏ x ˸ A , B

⟨_⟩ : ℕ → Set
⟨ _ ⟩ = ℕ

relation : (graph : ℕ) → ⟨ graph ⟩ → ⟨ graph ⟩ → Set
relation _ _ _ = ℕ
syntax relation G a b = a ≈⟨ G ⟩ b

choose : ℕ → ℕ → ℕ
choose a b = b
syntax choose a b = x ∶ a ∣ b x

ordinary : (x ∶ 1 ∣ 2 x) ≡ 2
ordinary = refl
|}
      in
      accepts
        (source
       ^ {|
check : (Σ g ꞉ ⟨ ∏ x ˸ ℕ , (x) ⟩ , 0 ≈⟨ ∏ x ˸ ℕ , (x) ⟩ g)
      ≡ Σ ℕ (λ _ → ℕ)
check = refl
|}
        );
      rejects
        (source ^ "bad : ℕ\nbad = ∏ ˸ ℕ , (zero)\n")
        "could not parse this operator application");
  it "should ensure that a variable can be an operator" (fun () ->
      accepts
        {|
fold : (_∙_ : ℕ → ℕ → ℕ) → ℕ → List ℕ → ℕ
fold _∙_ e [] = e
fold _∙_ e (x ∷ xs) = x ∙ fold _∙_ e xs
six : fold _+_ 0 (1 ∷ 2 ∷ 3 ∷ []) ≡ 6
six = refl
|});
  it "should ensure that applications that do not parse are errors" (fun () ->
      rejects "x : ℕ\nx = 1 +\n" "could not parse this operator application";
      rejects "x : ℕ\nx = + 1\n" "could not parse this operator application";
      (* Non-associative operators do not chain. *)
      rejects "x : Set\nx = 1 ≡ 1 ≡ 1\n"
        "could not parse this operator application";
      rejects "f : ℕ → ℕ\nf x + y = x\n" "too many arguments");
  it "should ensure that sections are functions of the open operand" (fun () ->
      accepts
        (map
       ^ {|
a : map (_+ 1) (1 ∷ 2 ∷ []) ≡ 2 ∷ 3 ∷ []
a = refl
b : map (10 *_) (1 ∷ 2 ∷ []) ≡ 10 ∷ 20 ∷ []
b = refl
c : map (_∷ []) (1 ∷ 2 ∷ []) ≡ (1 ∷ []) ∷ (2 ∷ []) ∷ []
c = refl
d : map (0 ∷_) ((1 ∷ []) ∷ []) ≡ (0 ∷ 1 ∷ []) ∷ []
d = refl
e : ℕ → ℕ
e = _+ 1
f : (2 +_) ≡ (λ n → suc (suc n))
f = refl
g : (_+ (1 + 2)) 3 ≡ 6
g = refl
h : (_+ ((_+ 2) 1)) 3 ≡ 6
h = refl
|}
        );
      (* The operand that is there keeps its side. *)
      accepts
        {|
infixl 6 _∸_
_∸_ : ℕ → ℕ → ℕ
m ∸ zero = m
zero ∸ suc n = zero
suc m ∸ suc n = m ∸ n
a : (_∸ 1) 5 ≡ 4
a = refl
b : (5 ∸_) 1 ≡ 4
b = refl
|};
      rejects "a : ℕ\na = (_+ 1) 2 3\n" "is not a function type";
      rejects "a : ℕ\na = _⊕ 1\n" "not in scope: _⊕");
  it "should introduce hidden result binders inside a trailing section"
    (fun () ->
      let composition =
        {|infixr 9 _∘_
_∘_ : {A : Set} {B : A → Set} {C : {x : A} → B x → Set} →
      (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) → (x : A) → C (g x)
f ∘ g = λ x → f (g x)
module _ (P Q R : ℕ → Set) where
  postulate step : ∀ {i} → Q i → R i
|}
      in
      let after =
        composition ^ "  after : (∀ {i} → P i → Q i) → ∀ {i} → P i → R i\n"
      in
      accepts (after ^ "  after = step ∘_\n");
      accepts (after ^ "  after g = step ∘ g\n");
      (* A partial application has no section binder to instantiate. *)
      rejects (after ^ "  after = _∘_ step\n") "!=<";
      rejects
        (composition
       ^ "  bad : (∀ {i} → P i → Q i) → ∀ {i} → P i → R 0\n  bad = step ∘_\n")
        "!=<";
      rejects ~options:"{-# OPTIONS --erasure #-}\n"
        {|_∙_ : ℕ → ℕ → ℕ
x ∙ y = y
bad : @0 ℕ → ℕ
bad = 0 ∙_
|}
        "[VariableIsErased]");
  it "should ensure that sections follow the precedence of their operator"
    (fun () ->
      let compose =
        "infixr 9 _∘_\n_∘_ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ\n(f ∘ g) x = f (g x)\n"
      in
      (* With the first hole open the rest is the right operand, which for a
     right-associative operator takes operators of the same level. *)
      accepts
        (compose
       ^ {|
a : (ℕ → ℕ) → ℕ → ℕ
a = _∘ suc ∘ suc
b : a suc 0 ≡ 3
b = refl
c : (_+ 1 * 2) 3 ≡ 5
c = refl
d : (1 + 2 +_) 3 ≡ 6
d = refl
e : (2 * 3 +_) 1 ≡ 7
e = refl
|}
        );
      rejects "a : ℕ → ℕ\na = _+ 1 + 2\n"
        "could not parse this operator application";
      rejects "a : ℕ → ℕ\na = 1 +_ * 2\n"
        "could not parse this operator application";
      rejects
        (compose ^ "a : (ℕ → ℕ) → ℕ → ℕ\na = suc ∘_ ∘ suc\n")
        "could not parse this operator application";
      rejects
        (compose ^ "a : (ℕ → ℕ) → ℕ → ℕ\na = suc ∘ suc ∘_\n")
        "could not parse this operator application");
  it "should find plain delimiters after a qualified first part" (fun () ->
      let modules =
        {|
module Index where
  infixl 5 _[_]=_
  _[_]=_ : ℕ → ℕ → ℕ → ℕ
  x [ i ]= y = x + i + y

module Alias = Index
|}
      in
      accepts
        (modules
       ^ {|
put : (1 Alias.[ 2 ]= 3) ≡ 6
put = refl

double : (1 Alias.[ (2 Index.[ 3 ]= 4) ]= 5) ≡ 15
double = refl
|}
        );
      rejects
        (modules ^ "bad = 1 Alias.[ 2 Alias.]= 3\n")
        "could not parse this operator application";
      rejects
        (modules ^ "bad = 1 Alias.[ 2 ]∷= 3\n")
        "could not parse this operator application");
  it "should resolve qualified sections in their module" (fun () ->
      accepts
        {|
open import Agda.Builtin.Nat using (_-_)

module Outer where
  module Ops where
    infixl 6 _⊖_
    _⊖_ : ℕ → ℕ → ℕ
    x ⊖ y = x - y

module Q = Outer

left : (Q.Ops._⊖ 2) 5 ≡ 3
left = refl
right : (5 Q.Ops.⊖_) 2 ≡ 3
right = refl

subtract-two : ℕ → ℕ
subtract-two = Q.Ops._⊖ 2
applied : subtract-two 5 ≡ 3
applied = refl
|};
      rejects
        {|
open import Agda.Builtin.Nat using (_-_)

module Hidden where
  private
    _⊖_ : ℕ → ℕ → ℕ
    x ⊖ y = x - y

bad : ℕ → ℕ
bad = Hidden._⊖ 2
|}
        "not in scope: Hidden._⊖");
  it "should keep plain delimiters after a qualified section opening" (fun () ->
      let source expr =
        {|{-# OPTIONS --safe #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
module U where
  _[_] : Nat → Nat → Nat
  a [ b ] = a + b
  _[_]′ : Nat → Nat → Nat
  a [ b ]′ = b
apply : (Nat → Nat) → Nat → Nat
apply f a = f a
ok : |}
        ^ expr ^ "\nok = refl\n"
      in
      accepts ~bare:true (source "apply U._[ 2 ] 3 ≡ 5");
      accepts ~bare:true (source "apply U._[ 2 ]′ 3 ≡ 2");
      accepts ~bare:true (source "apply (U._[ 2 ]) 3 ≡ 5");
      accepts ~bare:true (source "apply (3 U.[_]) 2 ≡ 5");
      accepts ~bare:true (source "apply (3 U.[_]′) 2 ≡ 2");
      accepts ~bare:true (source "apply (U._[_] 3) 2 ≡ 5");
      rejects ~bare:true (source "apply (3 U.[_]′) 2 ≡ 5") "!=<";
      rejects ~bare:true (source "apply (3 [_]) 2 ≡ 5") "not a function type";
      rejects ~bare:true (source "apply U._[ 2 ] 3 ≡ 2") "!=<";
      rejects ~bare:true (source "apply U._[ 2 U.] 3 ≡ 5") "could not parse";
      rejects ~bare:true (source "apply U._[ 2 3 ≡ 5") "could not parse";
      rejects ~bare:true (source "apply _[ 2 ] 3 ≡ 5") "not in scope");
  it "should select a qualified operator when its closing parts leave holes"
    (fun () ->
      let operators =
        {|
module Q where
  Hom[_][_,_] : ℕ → ℕ → ℕ → ℕ
  Hom[ a ][ b , c ] = a + b + c
Hom[_][_,_] : ℕ → ℕ → ℕ → ℕ
Hom[ a ][ b , c ] = a
|}
      in
      let source result =
        operators ^ {|
sum : ℕ → ℕ → ℕ
sum = Q.Hom[ 1 ][_,_]
ok : sum 2 3 ≡ |}
        ^ result ^ "\nok = refl\n"
      in
      accepts (source "6");
      rejects (source "1") "!=<";
      accepts
        (operators
       ^ {|
one : ℕ → ℕ
one = Q.Hom[ 1 ][ 2 ,_]
ok : one 3 ≡ 6
ok = refl
|});
      rejects (operators ^ "bad = Q.Hom[ 1 Q.][_,_]\n") "could not parse";
      rejects
        (operators ^ "open Q using (Hom[_][_,_])\nbad = Hom[ 1 ][_,_]\n")
        "ambiguous name";
      rejects
        (operators
       ^ {|
module S where
  foo : ℕ → ℕ → ℕ → ℕ
  foo a b c = a + b + c
  syntax foo a b c = Hom[ a ][ b , c ]
bad : ℕ → ℕ → ℕ
bad = S.Hom[ 1 ][_,_]
|}
        )
        "a notation can only be used with all of its parts");
  it "should keep the receiver supplied by a qualified record module" (fun () ->
      accepts
        {|
record R : Set where
  constructor pack
  field Hom[_][_,_] : ℕ → ℕ → ℕ → ℕ
open R using (Hom[_][_,_])
module Q = R (pack (λ a b c → a + b + c))
sum : ℕ → ℕ → ℕ
sum = Q.Hom[ 1 ][_,_]
ok : sum 2 3 ≡ 6
ok = refl
|});
  it "should join the closing parts of a constructor in an unopened module"
    (fun () ->
      let source suffix result =
        {|
module Q where
  data Pair : Set where
    ⟨_,_⟩ : ℕ → ℕ → Pair
use : (ℕ → Q.Pair) → ℕ → Q.Pair
use f a = f a
test : Q.Pair
test = use Q.⟨ zero |}
        ^ suffix ^ " zero\nlaw : test ≡ Q.⟨ zero , " ^ result
        ^ " ⟩\nlaw = refl\n"
      in
      accepts (source ",_⟩" "zero");
      rejects (source ",_⟩" "suc zero") "!=<";
      rejects (source "Q.,_⟩" "zero") "could not parse";
      rejects (source ",_⟫" "zero") "could not parse")
