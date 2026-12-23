let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should seal a checked pattern lambda with its nonterminating owner"
    (fun () ->
      let apply = "apply : (ℕ → ℕ) → ℕ → ℕ\napply f n = f n\n" in
      let mark = "{-# NON_TERMINATING #-}\n" in
      let held cases =
        "held : ℕ → ℕ\nheld n = apply (λ { " ^ cases ^ " }) n\n"
      in
      let source body = held ("zero → n ; (suc k) → " ^ body) in
      let checked body = apply ^ mark ^ source body in
      accepts (checked "held n");
      rejects (apply ^ source "held n") "termination checking failed";
      rejects (checked "true") "Bool !=< Nat";
      rejects (checked "_") "unsolved";
      rejects (apply ^ mark ^ held "zero → n") "incomplete pattern matching";
      rejects (checked "zero" ^ "bad : held 0 ≡ 0\nbad = refl\n") "!=<";
      rejects
        (checked "held n" ^ "spin : ℕ → ℕ\nspin n = spin n\n")
        "termination checking failed for spin");
  it
    "should keep the argument of a recursive instance field in a pattern lambda"
    (fun () ->
      let source argument =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
data T : Set where
  stop : T
  next : T → T
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
{-# INLINE case_of_ #-}
record Size (A : Set) : Set where
  field size : A → Nat
open Size {{...}}
instance
  measure : Size T
  measure .size t = suc (case t of λ where
    stop → zero
    (next u) → size %s)
|}
          argument
      in
      accepts ~bare:true (source "u");
      rejects ~bare:true (source "(next u)") "does not decrease");
  it "should infer a pattern lambda proof after a later field fixes its inputs"
    (fun () ->
      let source proof =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)

prove : Nat → (n : Nat) → suc n ≡ suc n
prove _ n = refl

T : Set₁
T = Σ Set λ A → A
pair : T
pair = Nat , zero

record Section : Set₁ where
  field
    A : Set
    f : A → Nat
    a : A
    law : Nat → f a ≡ f a
    fixed : (A , a) ≡ pair

test : Section
test = record
  { A = _
  ; f = λ { zero → 1 ; (suc n) → 2 }
  ; a = _
  ; law = λ { _ → %s }
  ; fixed = refl
  }
|}
          proof
      in
      accepts ~bare:true (source "prove zero _");
      rejects ~bare:true (source "prove zero 3") "!=<";
      rejects ~bare:true (source "prove _ _") "unsolved metavariable");
  it "should leave fields of an earlier implicit pair to the signature"
    (fun () ->
      let source body result =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
T : Set₁
T = Σ Set λ A → A
choose : {x : T} → (T → T) → T → T
choose {x} f y = %s

law : (x : T) → (λ (z : T) → %s) ≡ choose (λ { (A , a) → A , a })
law x = refl
|}
          body result
      in
      accepts ~bare:true (source "x" "x");
      rejects ~bare:true (source "y" "x") "!=<";
      rejects ~bare:true (source "y" "z") "unsolved metavariable");
  it "should infer branch levels when comparing a pattern family" (fun () ->
      let source ?(domain = "(Σ (↑ _ ⊤) λ _ → Set)") level proof =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Primitive using (Level; _⊔_; lzero; lsuc)
private variable a : Level
record ↑ ℓ (A : Set a) : Set (a ⊔ ℓ) where
  constructor lift
  field lower : A
T : Set₁
T = Σ (↑ (lsuc lzero) ⊤) λ _ → Set
M : Set₁
M = Σ T λ { (_ , A) → ↑ (lsuc lzero) A → ↑ (lsuc lzero) A → ↑ (lsuc lzero) A }
law : M ≡ Σ %s λ { (_ , A) → ↑ %s A → ↑ _ A → ↑ _ A }
law = %s
|}
          domain level proof
      in
      accepts ~bare:true (source "_" "refl");
      accepts ~bare:true (source ~domain:"T" "_" "refl");
      rejects ~bare:true (source "lzero" "refl")
        "lambda conflicts with the expected result";
      rejects ~bare:true (source "_" "_") "unsolved metavariable";
      rejects ~bare:true
        (source "_" "refl"
       ^ {|
K : Set₁ → Set
K _ = ⊤
unresolved : K (Σ T λ { (_ , A) → ↑ _ A → ↑ (lsuc lzero) A })
unresolved = Agda.Builtin.Unit.tt
|}
        )
        "unsolved metavariable");
  it "should let the enclosing call determine a pattern lambda's instance"
    (fun () ->
      let source extra call =
        {|{-# OPTIONS --erasure #-}
module cvbase where
data N : Set where z : N
data _≡_ (x : N) : N → Set where refl : x ≡ x
data Erase (A : Set) : Set where hide : @0 A → Erase A
postulate ifEqual : ∀ {B : Set} (x y : N) → (@0 {{x ≡ y}} → B) → B → B
data T (A : Set) : Set where t : A → T A
data U (A : Set) : Set where u : A → U A
record Monad (M : Set → Set) : Set₁ where
  field ret : {A : Set} → A → M A
open Monad {{...}} using (ret)
instance
  mt : Monad T
  mt .ret = t
|}
        ^ extra
        ^ {|  mu : Monad U
  mu .ret = u
postulate fail : ∀ {A} → T A
f : (x y : N) → T (Erase (x ≡ y))
f x y = ifEqual x y (λ where {{refl}} → |}
        ^ call ^ ") fail\n"
      in
      let same = "  mt' : Monad T\n  mt' .ret = t\n" in
      let body = "ret (hide refl)" in
      accepts ~bare:true (source "" body);
      accepts ~bare:true (source same "ret {M = T} (hide refl)");
      accepts ~bare:true (source "  mt' : Monad T\n  mt' = mt\n" body);
      rejects ~bare:true (source same body) "Resolve instance argument";
      rejects ~bare:true (source "" "ret z") "No instance of type Monad";
      rejects ~bare:true (source "" "ret _") "unsolved metavariable");
  it "should let a pending constructor select the type of case branches"
    (fun () ->
      let source =
        {|
module test where
data B : Set where
  yes no : B
data V : Set where
  wrap : B → V
data W : Set where
  wrap : B → W
data R : Set where
  step : B → V → R
data S : Set where
  step : B → W → S

app : {A : Set} {P : A → Set} → ((x : A) → P x) → (x : A) → P x
app f x = f x

case : {A B : Set} → A → (A → B) → B
case x f = f x
|}
      in
      let body result scrutinee last =
        source ^ "test : B → " ^ result ^ "\ntest x = app (step x) (case "
        ^ scrutinee ^ " λ where\n  yes → wrap yes" ^ last ^ ")\n"
      in
      let branch result term = body result "x" ("\n  no → " ^ term) in
      accepts ~bare:true (branch "R" "wrap no");
      accepts ~bare:true (branch "S" "wrap no");
      rejects ~bare:true (branch "R" "wrap (V.wrap no)") "V !=< B";
      rejects ~bare:true (branch "R" "W.wrap no") "V → R !=< W → R";
      rejects ~bare:true (branch "R" "wrap _") "unsolved metavariable";
      rejects ~bare:true (body "R" "x" "") "incomplete pattern matching";
      rejects ~bare:true
        (body "R" "yes" "\n  no → wrap no")
        "ambiguous constructor";
      rejects ~bare:true (branch "_" "wrap no") "ambiguous constructor");
  it "should preserve operands around closed mixfix lambda patterns" (fun () ->
      accepts
        {|
module Boxes where
  data Box : Set where
    ⌞_⌟ : ℕ → Box

combine : ℕ → {seed : ℕ} → Boxes.Box → Boxes.Box → ℕ
combine = λ where p {seed = n} Boxes.⌞ m ⌟ Boxes.⌞ k ⌟ → p + n + m * k

computed : combine 5 {seed = 2} (Boxes.⌞ 3 ⌟) (Boxes.⌞ 4 ⌟) ≡ 19
computed = refl

read : Boxes.Box → ℕ
read = λ { Boxes.⌞ n ⌟ → n }

reads : read (Boxes.⌞ 7 ⌟) ≡ 7
reads = refl
|});
  it
    "should require grouping around open operators and constructor applications"
    (fun () ->
      let data =
        {|
data Box : Set where
  box_ : ℕ → Box
  _pair_ : ℕ → ℕ → Box
  plain : ℕ → Box

read : Box → ℕ
|}
      in
      accepts
        (data
       ^ {|
read = λ where
  (box n) → n
  (m pair n) → m
  (plain n) → n
|});
      rejects (data ^ "read = λ where box n → n\n") "could not parse";
      rejects (data ^ "read = λ { m pair n → m }\n") "could not parse";
      rejects
        {|
data Box : Set where
  plain : ℕ → Box

read : Box → ℕ
read = λ where plain n → n
|}
        "too few arguments in a constructor pattern");
  it "should select a unique reading of a constructor part that is also a name"
    (fun () ->
      accepts
        {|
data Box : Set where
  left : Box
  left_right : ℕ → Box

read : ℕ → Box → ℕ
read = λ where
  n left → n
  n left m right → m

reads : read 9 (left_right 7) ≡ 7
reads = refl
|};
      accepts
        {|
module Boxes where
  data Box : Set where
    left_right : ℕ → Box
  left : ℕ
  left = 0

right : ℕ
right = 1

read : Boxes.Box → ℕ
read = λ where Boxes.left n right → n
|};
      rejects
        {|
data Box : Set where
  left right : Box
  left_right : ℕ → Box

read : Box → ℕ
read = λ where left n right → n
|}
        "ambiguous mixfix patterns");
  it "should keep names from ordinary function notation as separate operands"
    (fun () ->
      accepts
        {|
left_right : ℕ → ℕ
left n right = n

middle : ℕ → ℕ → ℕ → ℕ
middle = λ where left n right → n

computed : middle 1 3 5 ≡ 3
computed = refl
|});
  it "should resolve a closed pattern synonym in a lambda" (fun () ->
      accepts
        {|
data Box : Set where
  box : ℕ → Box

pattern ⌈_⌉ n = box n

read : Box → ℕ
read = λ where ⌈ n ⌉ → n

computed : read (box 7) ≡ 7
computed = refl
|});
  it "should report the operand ambiguity limit as resource exhaustion"
    (fun () ->
      rejects
        {|
data Box : Set where
  left right : Box
  left_right : ℕ → Box

many : Box → Box → Box → Box → Box → Box
many = λ where left right left right left → left
|}
        "checking resource budget exhausted");
  it "should verify coverage after grouping lambda operands" (fun () ->
      rejects
        {|
data Box : Set where
  empty : Box
  ⌞_⌟ : ℕ → Box

read : Box → ℕ
read = λ where ⌞ n ⌟ → n
|}
        "incomplete pattern matching");
  it "should check absurd patterns nested inside a braced lambda clause"
    (fun () ->
      let box = {|
data Box (A : Set) : Set where
  box : A → Box A
|} in
      accepts (box ^ "f : Box ⊥ → ℕ\nf = λ { (box ()) }\n");
      rejects (box ^ "f : Box ℕ → ℕ\nf = λ { (box ()) }\n") "not absurd")
