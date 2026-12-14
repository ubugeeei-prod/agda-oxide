let describe, equal_int, failf = Test.(describe, equal_int, failf)
let accepts, check, rejects = Source_cases.(accepts, check, rejects)

let () =
  describe "operators" @@ fun it ->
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
  it "should ensure that operators of several parts have sections too"
    (fun () ->
      accepts
        {|
if_then_else_ : {A : Set} → ℕ → A → A → A
if zero then x else y = y
if suc n then x else y = x
infix 5 _⟨_⟩_
_⟨_⟩_ : ℕ → (ℕ → ℕ → ℕ) → ℕ → ℕ
x ⟨ f ⟩ y = f x y
a : (if 1 then 2 else_) 3 ≡ 2
a = refl
b : (_⟨ _+_ ⟩ 2) 3 ≡ 5
b = refl
c : (3 ⟨ _+_ ⟩_) 2 ≡ 5
c = refl
|});
  it "should ensure that a hole between two parts may be left open" (fun () ->
      let pairs =
        {|
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
⟨_,_⟩ : ℕ → ℕ → ℕ × ℕ
⟨ a , b ⟩ = a , b
|}
      in
      accepts
        (pairs
       ^ {|
a : ⟨ 1 ,_⟩ 2 ≡ (1 , 2)
a = refl
b : ⟨_, 2 ⟩ 1 ≡ (1 , 2)
b = refl
if_then_else_ : Bool → ℕ → ℕ → ℕ
if true then a else b = a
if false then a else b = b
c : (if_then 1 else 2) true ≡ 1
c = refl
d : (if true then_else 2) 5 ≡ 5
d = refl
d₂ : if true then_else_ 5 2 ≡ 5
d₂ = refl
d₃ : if_then 5 else_ false 2 ≡ 2
d₃ = refl
apply : (ℕ → ℕ × ℕ) → ℕ → ℕ × ℕ
apply f n = f n
e : apply ⟨ 3 ,_⟩ 4 ≡ (3 , 4)
e = refl
f : ℕ → ℕ × ℕ
f = ⟨ 7 ,_⟩
|}
        );
      (* It is a function of the operand that is not there. *)
      rejects
        (pairs ^ "bad : ℕ × ℕ\nbad = ⟨ 1 ,_⟩\n")
        "Nat → Nat × Nat !=< Nat × Nat";
      (* A variable of that name is the variable. *)
      accepts (pairs ^ "g : ℕ → ℕ × ℕ\ng ,_⟩ = ⟨ 1 , ,_⟩ ⟩\n"));
  it
    "should ensure that a name that is also an operator part is read by its \
     place" (fun () ->
      (* The operator has a part of its own: the prelude's [_+_] is in scope,
     and a second definition of that name would be refused. *)
      let parity =
        {|
data Sign : Set where
  - ⊹ : Sign
data Parity : Set where
  0ℙ 1ℙ : Parity
infixl 7 _⊹_
_⊹_ : Parity → Parity → Parity
0ℙ ⊹ p = p
1ℙ ⊹ 0ℙ = 1ℙ
1ℙ ⊹ 1ℙ = 0ℙ
f : Sign → Parity
f ⊹ = 0ℙ
f - = 1ℙ
|}
      in
      (* A clause head defines the operator whose signature is waiting; in a
     pattern and alone the name is the constructor. *)
      accepts
        (parity
       ^ {|
a : f ⊹ ≡ 0ℙ
a = refl
b : Sign
b = ⊹
c : Parity → Parity → Parity
c = _⊹_
d : _⊹_ 1ℙ 1ℙ ≡ 0ℙ
d = refl
|}
        );
      (* In an expression that can be read both ways neither reading is taken. *)
      rejects (parity ^ "a : 1ℙ ⊹ 1ℙ ≡ 0ℙ\na = refl\n") "ambiguous";
      rejects (parity ^ "c : Parity\nc = f ⊹ ⊹ f -\n") "ambiguous";
      rejects
        (parity ^ "g : Sign → Sign → Sign\ng s t = s\nd : Sign\nd = g ⊹ -\n")
        "ambiguous");
  it "should ensure that a name with an underscore is still a name" (fun () ->
      (* In a pattern it is a variable, and in scope it is that variable. *)
      accepts "a : ℕ → ℕ\na _+ = _+\nb : (_+ 1) 2 ≡ 3\nb = refl\n";
      accepts "f : (ℕ → ℕ) → ℕ\nf _+ = _+ 1\nb : f suc ≡ 2\nb = refl\n";
      rejects "f : List ℕ → ℕ\nf (_∷ xs) = 0\nf [] = 1\n"
        "only a constructor can be applied");
  it "should ensure that prefix and postfix operators keep to their form"
    (fun () ->
      let operators =
        "infix 6 ⊖_\n\
         ⊖_ : ℕ → ℕ\n\
         ⊖ n = n\n\
         infix 6 _‼\n\
         _‼ : ℕ → ℕ\n\
         n ‼ = n\n\
         infixl 6 _⊕_\n\
         _⊕_ : ℕ → ℕ → ℕ\n\
         m ⊕ n = m + n\n\
         infixr 6 _⊗_\n\
         _⊗_ : ℕ → ℕ → ℕ\n\
         m ⊗ n = m + n\n"
      in
      let parses expression =
        accepts (operators ^ "a : ℕ\na = " ^ expression ^ "\n")
      in
      let fails expression =
        rejects
          (operators ^ "a : ℕ\na = " ^ expression ^ "\n")
          "could not parse this operator application"
      in
      List.iter parses
        [
          "⊖ ⊖ 1";
          "1 ‼ ‼";
          "⊖ 1 ⊗ 2";
          "1 ⊗ ⊖ 2";
          "1 ‼ ⊕ 2";
          "1 ⊕ 2 ‼";
          "⊖ 1 * 2";
          "1 * 2 ‼";
        ];
      List.iter fails
        [
          "⊖ 1 ⊕ 2";
          "1 ⊕ ⊖ 2";
          "1 ‼ ⊗ 2";
          "1 ⊗ 2 ‼";
          "⊖ 1 ‼";
          "1 * ⊖ 2";
          "1 ‼ * 2";
        ]);
  it "should ensure that a shared constructor name has one fixity" (fun () ->
      let own declaration =
        declaration ^ "data V : Set where\n  [] : V\n  _∷_ : ℕ → V → V\n"
      in
      (* A declaration without a fixity takes the one the name already has, in
     expressions and in patterns. *)
      accepts
        (own ""
       ^ {|
l : List ℕ
l = 1 ∷ 2 ∷ []
v : V
v = 1 ∷ 2 ∷ []
f : V → ℕ
f [] = 0
f (x ∷ y ∷ zs) = x
f (x ∷ []) = x
|}
        );
      accepts
        (own "infixr 5 _∷_\n"
       ^ "v : V\nv = 1 ∷ 2 ∷ []\nl : List ℕ\nl = 1 ∷ 2 ∷ []\n");
      (* One level with two associativities is not associative. *)
      accepts (own "infix 5 _∷_\n" ^ "l : List ℕ\nl = 1 ∷ []\n");
      rejects
        (own "infix 5 _∷_\n" ^ "l : List ℕ\nl = 1 ∷ 2 ∷ []\n")
        "could not parse this operator application";
      rejects
        "infixl 5 _∷_\n\
         data V : Set where\n\
        \  [] : V\n\
        \  _∷_ : V → ℕ → V\n\
         v : V\n\
         v = [] ∷ 1 ∷ 2\n"
        "could not parse this operator application";
      (* Two levels are ambiguous even for a single use. *)
      rejects
        (own "infixr 4 _∷_\n" ^ "v : V\nv = 1 ∷ []\n")
        "different precedence levels";
      (* The name itself is still usable. *)
      accepts (own "infixr 4 _∷_\n" ^ "v : V\nv = _∷_ 1 []\n"));
  it "should select an infix binding only when one whole parse survives"
    (fun () ->
      let definitions =
        {|
module A where
  infix 4 _⇔_
  _⇔_ : ℕ → ℕ → ℕ
  x ⇔ y = y

module B where
  infix 3 _⇔_
  _⇔_ : ℕ → ℕ → ℕ
  x ⇔ y = x

infix 4 _≈_
_≈_ : ℕ → ℕ → ℕ
x ≈ y = y
|}
      in
      let ordered = definitions ^ "open A\nopen B\n" in
      let reversed = definitions ^ "open B\nopen A\n" in
      let unique =
        {|
left : (0 ≈ 1 ⇔ (2 ≈ 3)) ≡ 1
left = refl
right : (0 ⇔ 1 ≈ 2) ≡ 0
right = refl

infix 3 _⋄_
_⋄_ : ℕ → ℕ → ℕ
x ⋄ y = y
higher : (0 ⋄ 1 ⇔ 2) ≡ 2
higher = refl
|}
      in
      accepts (ordered ^ unique);
      accepts (reversed ^ unique);
      rejects (ordered ^ "bad : ℕ\nbad = 1 ⇔ 2\n") "different precedence levels";
      rejects
        (ordered ^ "bad : ℕ\nbad = (0 ≈ 1) ⇔ (2 ≈ 3)\n")
        "different precedence levels";
      rejects (ordered ^ "wrong : (0 ≈ 1 ⇔ 2) ≡ 2\nwrong = refl\n") "!=<";
      rejects
        (definitions
       ^ "open A\nopen B renaming (_⇔_ to infix 2 _⇔_)\nbad : ℕ\nbad = 1 ⇔ 2\n"
        )
        "different precedence levels");
  it "should ensure that subscripts spell universe levels" (fun () ->
      accepts {|
a : Set₁
a = Set
b : Set₂
b = Set₁
c : Set₁₁
c = Set₁₀
|};
      rejects "a : Set₁\na = Set₁\n" "Set₂ !=< Set₁";
      rejects "a : Setₓ\na = Set\n" "not in scope: Setₓ";
      (* A local name shadows the sort. *)
      accepts "shadow : (Set : Set₁) → Set₁\nshadow Set = Set\n");
  it "should check natural literals up to the arbitrary-precision bound"
    (fun () ->
      accepts "x : ℕ\nx = 4611686018427387903\n";
      accepts "x : ℕ\nx = 99999999999999999999999999\n";
      accepts "x : ℕ\nx = 340282366920938463463374607431768211456\n";
      (* 2^32768 needs one byte more than the bound allows. *)
      rejects
        ("x : ℕ\nx = 0x1" ^ String.make 8192 '0' ^ "\n")
        "outside the supported range")
