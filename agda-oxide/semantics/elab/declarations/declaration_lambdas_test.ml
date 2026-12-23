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
