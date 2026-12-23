let describe, equal_int = Test.(describe, equal_int)
let accepts, definitions, rejects = Source_cases.(accepts, definitions, rejects)

let () =
  describe "definitions" @@ fun it ->
  Definition_closing_test.register it;
  Definition_translation_test.register it;
  Definition_clauses_test.register it;
  Definition_inline_test.register it;
  Definition_postponement_test.register it;
  Definition_completion_test.register it;
  Definition_body_test.register it;
  Definition_groups_test.register it;
  Definition_ranges_test.register it;
  it "should recover a generalized index in a refined local signature"
    (fun () ->
      let source argument body =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
data N : Set where z f : N
data T (k : N) : Set where c : T k
record Config : Set where
  field
    {k} : N
    {ctx} : T k
    s : N
module Inner (config : Config) where
  open Config config
  data H (A : T k) : Set where h : H A
  private variable
    A : T _
  opaque
    reduce : s ≡ z → H A → T k
    reduce refl x = helper x
      where
      helper : H %s → T k
      helper _ = %s
|}
          argument body
      in
      accepts ~bare:true (source "A" "c");
      rejects ~bare:true (source "c" "c") "!=<";
      rejects ~bare:true (source "A" "_") "unsolved metavariable");
  it "should infer an earlier projection after a field becomes a constructor"
    (fun () ->
      let prefix =
        {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
data N : Set where z f : N
data T (k : N) : Set where c : T k
data V {k : N} : T k → Set where v : V c
record Config : Set where
  field
    {k} : N
    {ctx} : T k
    s : N
    tail : T s
    after : V tail
module Inner (config : Config) where
  open Config config
|}
      in
      let source body =
        prefix
        ^ {|  opaque
    reduce : s ≡ z → V ctx → V ctx
    reduce refl x = helper x
      where
      helper : V ctx → V ctx
      helper y = |}
        ^ body ^ "\n"
      in
      accepts ~bare:true (source "y");
      rejects ~bare:true (source "after") "!=<";
      rejects ~bare:true (source "_") "unsolved metavariable";
      let nested endpoint =
        prefix
        ^ {|
  data Step : T k → T k → Set where
    rr : {t : T k} → Step t t
  data Related (t : T k) : Set where
    level : (s ≡ z → Step t c) → Related t
  opaque
    check : Related |}
        ^ endpoint ^ {|
    check = level (λ { refl → rr })
|}
      in
      accepts ~bare:true (nested "c");
      rejects ~bare:true (nested "ctx") "!=<");
  it "should not generalize an omitted field of a constructor alias" (fun () ->
      let source alias =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
data T : Bool → Set where
  c : {b : Bool} → T b
%s
|}
          alias
      in
      List.iter
        (fun binding -> rejects ~bare:true (source binding) "unsolved")
        [ "alias = c"; "private\n  alias = c" ];
      accepts ~bare:true (source "alias = c {true}");
      accepts ~bare:true
        (source "alias : {b : Bool} → T b\nalias = c\nx = alias {false}"));
  it "should share a constructor's omitted field in an inferred let" (fun () ->
      let source ?(block = "opaque") ?(binding = "c") type_ body =
        let indent = if block = "" then "" else "  " in
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
data T : Bool → Set where
  c : {b : Bool} → T b
  before : {b : Bool} → Bool → T b
  after : Bool → {b : Bool} → T b
data Seen {b : Bool} (t : T b) : Set where seen : Seen t
data Yes (t : T true) : Set where yes : Yes t
data No (t : T false) : Set where no : No t
data Both (A B : Set) : Set where both : A → B → Both A B

alias : {b : Bool} → T b
alias = c

%s
%stest : let A = %s in %s
%stest = %s
|}
          block indent binding type_ indent body
      in
      let inferred = "Both (Seen A) (Yes A)" and body = "both seen yes" in
      let incompatible = "Both (Yes A) (No A)" and wrong = "both yes no" in
      List.iter
        (fun block ->
          accepts ~bare:true (source ~block inferred body);
          rejects ~bare:true (source ~block incompatible wrong) "!=<")
        [ "opaque"; "abstract"; "" ];
      accepts ~bare:true (source ~binding:"(c)" inferred body);
      accepts ~bare:true (source ~binding:"after true" inferred body);
      accepts ~bare:true
        (source ~binding:"before" "Both (Seen (A true)) (Yes (A false))" body);
      accepts ~bare:true (source ~binding:"alias" incompatible wrong);
      accepts ~bare:true
        (source ~binding:"after" "Both (Yes (A true)) (No (A false))" wrong);
      rejects ~bare:true (source "Seen A" "seen")
        "Missing type signature for opaque definition test.";
      rejects ~bare:true (source inferred "both seen no") "!=<");
  it "should share generalized indices with annotations on telescope lets"
    (fun () ->
      let source annotation value =
        {|module test where
data N : Set where z : N
data T (n : N) : Set where wrap : T n
variable n m : N
f : (x : T n) (let y : T |}
        ^ annotation ^ "\n                   y = " ^ value
        ^ ") → T n\nf x = x\n"
      in
      accepts ~bare:true (source "n" "x");
      rejects ~bare:true (source "n" "z") "N !=< T n";
      rejects ~bare:true (source "m" "x") "distinct generalized variables";
      rejects ~bare:true (source "z" "x")
        "cannot be fixed to a data constructor");
  it "should check erased definitions in compile-time mode" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      accepts ~options
        {|
@0 spec : (@0 n : ℕ) → ℕ
spec n = helper
  where helper : ℕ
        helper = n

postulate @0 P : ℕ

@0 uses : ℕ
uses = P
|};
      rejects ~options
        "@0 g : ℕ\ng = 1\n\nf : ℕ\nf = h\n  where h : ℕ\n        h = g\n"
        "[DefinitionIsErased]";
      (* A variable declared [@0] becomes an erased argument of what uses
         it, so it may appear only where nothing runs. *)
      let variable = "variable\n  @0 n : ℕ\n" in
      accepts ~options
        (variable
       ^ "data Vec (A : Set) : ℕ → Set where\n\
         \  [] : Vec A zero\n\
         \  _∷_ : A → Vec A n → Vec A (suc n)\n\
          size : Vec ℕ n → ℕ\n\
          size [] = zero\n\
          size (_ ∷ xs) = suc (size xs)\n\
          erasedSize : {@0 m : ℕ} → Vec ℕ m → ℕ\n\
          erasedSize = size\n");
      rejects ~options
        (variable ^ "leak : n ≡ n → ℕ\nleak {n} _ = n\n")
        "[VariableIsErased]";
      rejects ~options
        (variable ^ "module M (p : n ≡ n) where\n  leak : ℕ\n  leak = n\n")
        "[VariableIsErased]");
  it "should infer a let function's missing type from its binders and use"
    (fun () ->
      let local body use =
        "f : ℕ → ℕ\nf n = let g : _; g " ^ body ^ " in " ^ use ^ "\n"
      in
      accepts (local "x = suc x" "g n" ^ "ok : f 2 ≡ 3\nok = refl\n");
      accepts (local "x = x" "g n");
      accepts (local "x y = x + y" "g n n");
      accepts (local "{x} = suc x" "g {n}");
      rejects (local "x = x" "1") "unsolved metavariable";
      rejects (local "x = g x" "g n") "not in scope: g";
      rejects (local "x = suc x" "g true") "Bool !=< Nat";
      rejects (local "x = true" "g n") "Bool !=< Nat");
  it "should use each let definition in the very next binding" (fun () ->
      let source =
        {|
record Pair : Set where
  constructor pair
  field first second : ℕ

from-pattern : ℕ → ℕ
from-pattern x =
  let pair x _ = pair (suc x) zero
      pair next _ = pair x zero
  in next

from-name : ℕ → ℕ
from-name x =
  let x = suc x
      next = x
  in next
|}
      in
      Source_cases.accepts
        (source
       ^ {|
pattern-proof : from-pattern 4 ≡ 5
pattern-proof = refl
name-proof : from-name 4 ≡ 5
name-proof = refl
|}
        );
      Source_cases.rejects
        (source ^ "wrong : from-pattern 4 ≡ 4\nwrong = refl\n")
        "!=<");
  it "should keep a pattern variable visible inside its typed replacement"
    (fun () ->
      let source =
        {|
increment : ℕ → ℕ
increment x =
  let x : ℕ
      x = suc x
      y = x
  in y
|}
      in
      accepts (source ^ "good : (n : ℕ) → increment n ≡ suc n\ngood n = refl\n");
      rejects (source ^ "bad : increment 0 ≡ 0\nbad = refl\n") "!=<";
      rejects "f : Bool → ℕ\nf x = let x : ℕ\n          x = suc x\n      in x\n"
        "Bool !=< Nat");
  it "should use the preceding let value when rebinding its name" (fun () ->
      let local lines value =
        "v : ℕ\nv = let "
        ^ String.concat "\n        " lines
        ^ "\n    in " ^ value ^ "\n"
      in
      let two lines value =
        accepts (local lines value ^ "proof : v ≡ 2\nproof = refl\n")
      in
      two [ "x = 1"; "x = suc x" ] "x";
      two [ "x = 0"; "x = suc x"; "old = x"; "x = suc x" ] "suc old";
      two [ "x = 1"; "x : ℕ"; "x = suc x" ] "x";
      two [ "f x = x"; "f x = suc (f x)" ] "f 1";
      two [ "f : ℕ → ℕ"; "f x = x"; "f : ℕ → ℕ"; "f x = suc (f x)" ] "f 1";
      rejects (local [ "x = x"; "x = 2" ] "x") "not in scope: x";
      rejects
        (local [ "x : ℕ"; "x : ℕ"; "x = 1" ] "x")
        "duplicate definition of x";
      rejects
        (local [ "x : ℕ"; "x = 1"; "x = suc x" ] "x")
        "not a valid let binding";
      rejects
        (local [ "x = 1"; "x = suc x" ] "x" ^ "bad : v ≡ 1\nbad = refl\n")
        "!=<");
  it "should shadow a constructor only in the body of a bare let" (fun () ->
      let source =
        "data Kind : Set where tm lvl : Kind\n\
         choose : Kind → ℕ\n\
         choose tm = 1\n\
         choose lvl = 2\n"
      in
      accepts
        (source
       ^ "x : ℕ\nx = let tm = choose tm in tm\nvalue : x ≡ 1\nvalue = refl\n");
      rejects (source ^ "x : Kind\nx = let tm = choose tm in tm\n") "!=<";
      rejects
        (source ^ "x : ℕ\nx = let suc n = 1 in n\n")
        "a pattern binder needs the constructor of a record with eta");
  it "should infer a let pattern's parameters from its use" (fun () ->
      let declarations =
        {|
open import Agda.Builtin.Sigma

select : ∀ {A : Set} → Σ (A → A) (λ _ → ℕ)
select = (λ x → x) , 0
|}
      in
      accepts
        (declarations
       ^ {|
run : ℕ → ℕ
run n = let f , _ = select in f n

checked : run 42 ≡ 42
checked = refl
|}
        );
      rejects
        (declarations ^ {|
unused : ℕ
unused = let f , _ = select in 0
|})
        "unsolved metavariable");
  it "should infer an argument-free definition in its own where block"
    (fun () ->
      let local rhs declarations =
        "f : ℕ → ℕ\nf n = " ^ rhs ^ " where\n  q = t where\n    " ^ declarations
        ^ "\n"
      in
      accepts (local "q" "t = suc n" ^ "proof : f 2 ≡ 3\nproof = refl\n");
      accepts "q = t where\n  t = suc 2\nproof : q ≡ 3\nproof = refl\n";
      rejects (local "t" "t = suc n") "not in scope: t";
      let duplicate = "duplicate definition of q" in
      rejects "q = q where\n  q = 0\n" duplicate;
      rejects "q = q module Here where\n  q = 0\n" duplicate;
      rejects "f : ℕ\nf = q where\n  q = q where\n    q = 1\n" duplicate;
      rejects (local "q" "t : ℕ") "missing definition of t";
      rejects (local "q" "t = true") "Bool !=< Nat";
      rejects (local "q" "t = f n") "termination checking failed for f";
      rejects "q = 0 where\n  unused : ℕ\n  unused = true\n" "Bool !=< Nat";
      rejects "q x = t where\n  t = x\n" "missing type signature for q";
      rejects
        "f : ℕ\nf = let q = t module Here where\n          t = 2\n    in q\n"
        "not a valid let binding";
      rejects
        {|f : ℕ
f = let q = t where
          t = 2
    in q
|}
        "not a valid let binding");
  let where_blocks_see_the_clause's_variables () =
    accepts
      {|
f : ℕ → ℕ → ℕ
f m n = helper + helper
  where
  helper : ℕ
  helper = m * n
a : f 2 3 ≡ 12
a = refl
g : ℕ → ℕ
g zero = base
  where
  base = 7
g (suc n) = n
b : g 0 ≡ 7
b = refl
|};
    (* A where block belongs to one clause only. *)
    rejects {|
g : ℕ → ℕ
g zero = base
  where
  base = 7
g (suc n) = base
|}
      "not in scope: base"
  in

  let local_signature =
    {|
data Witness (A : Set) : Set where
  witness : A → Witness A

Claim : {A : Set} → Witness A → Set
Claim value = ℕ
|}
  in
  it "should ensure that a signature needs a definition and the reverse"
    (fun () ->
      rejects "f : ℕ → ℕ\n" "missing definition of f";
      rejects "f : ℕ\ng : ℕ\ng = 0\n" "missing definition of f";
      rejects "f zero = 0\n" "missing type signature for f";
      rejects "f : ℕ → ℕ\nf n = n\ng n = n\n" "missing type signature for g");
  it
    "should ensure that a definition without a signature takes the inferred \
     type" (fun () ->
      accepts
        {|
two = suc (suc zero)
a : two ≡ 2
a = refl
ℕ′ = ℕ
b : ℕ′
b = two
|};
      rejects "two = suc (suc zero)\nb : Bool\nb = two\n" "!=<");
  it "should ensure that clauses of a function are contiguous" (fun () ->
      rejects {|
f : ℕ → ℕ
f zero = 0
g : ℕ
g = 1
f (suc n) = n
|}
        "incomplete pattern matching");
  it "should ensure that anonymous definitions are checked and not named"
    (fun () ->
      equal_int ~expected:1 (definitions "_ : 1 + 1 ≡ 2\n_ = refl\n" - 1);
      accepts "_ : ℕ\n_ = 0\n_ : Bool\n_ = true\n";
      rejects "_ : 1 + 1 ≡ 3\n_ = refl\n" "!=<";
      rejects "_ : ℕ\n" "missing definition");
  it "should ensure that where blocks see the clause's variables"
    where_blocks_see_the_clause's_variables;
  it "should infer local types from the enclosing clause" (fun () ->
      accepts
        (local_signature
       ^ {|
use : Witness ℕ → _
use value = helper value 0
  where
  helper : ∀ value (claim : Claim value) → ℕ
  helper (witness _) claim = claim

other : Witness ℕ → ℕ
other value = helper value 0
  module Named where
    helper : ∀ value (claim : Claim value) → ℕ
    helper (witness _) claim = claim

exported : Named.helper (witness 0) (witness 0) 1 ≡ 1
exported = refl

separate : Witness Bool → ℕ
separate value = helper value 0
  where
  helper : ∀ value (claim : Claim value) → ℕ
  helper (witness _) claim = claim
|}
        );
      accepts {|
use : ℕ → ℕ
use n = here n
  where
  here = λ x → x
|});
  it "should reject local types that the enclosing clause leaves open"
    (fun () ->
      rejects
        (local_signature
       ^ {|
unused : Witness ℕ → ℕ
unused value = 0
  where
  helper : ∀ value (claim : Claim value) → ℕ
  helper (witness _) claim = claim
|}
        )
        "unsolved metavariable";
      rejects
        (local_signature
       ^ {|
unused : Witness ℕ → ℕ
unused value = 0
  module Unused where
    helper : ∀ value (claim : Claim value) → ℕ
    helper (witness _) claim = claim
|}
        )
        "unsolved metavariable";
      rejects {|
bad : ℕ
bad = helper
  where
  helper : ℕ
  helper = _
|}
        "unsolved metavariable");
  it "should split a local signature's hole after the enclosing use fixes it"
    (fun () ->
      let source list body =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K #-}
module test where
data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A
infixr 5 _∷_
data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)
infix 4 _∈_
first : {A : Set} {x y z : A} → x ∈ %s → x ∈ %s
first {y = y} {z = z} m = %s
  where
    go : _ ∈ %s → _ ∈ %s
    go here = here
    go (there ())
|}
          list list body list list
      in
      accepts ~bare:true (source "y ∷ []" "go m");
      rejects ~bare:true
        (source "y ∷ z ∷ []" "go m")
        "this pattern is not absurd: the constructor here applies";
      rejects ~bare:true (source "y ∷ []" "m")
        "cannot decide whether the constructor here applies");
  it "should ensure that a recursive call under applied lemmas is checked"
    (fun () ->
      (* While a function is being defined its own calls are stuck. A lemma
     applied to such a call is stuck on it too, and stays so until the
     definition is complete. *)
      accepts
        {|
sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl
cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl
trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q
+-identityʳ : ∀ n → n + 0 ≡ n
+-identityʳ zero = refl
+-identityʳ (suc n) = sym (cong suc (sym (+-identityʳ n)))
+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = trans refl (trans (cong suc (+-suc m n)) refl)
|});
  it "should ensure that postulates and generalizable variables are declared"
    (fun () ->
      accepts {|
postulate
  A : Set
  a : A
  f : A → A
x : A
x = f (f a)
|};
      accepts
        {|
variable
  B : Set
  n : ℕ
id : B → B
id x = x
one : id 1 ≡ 1
one = refl
|});
  it "should reject a definition resumed after another declaration" (fun () ->
      rejects "f : ℕ\nf = 0\ng : ℕ\ng = 0\nf = 1\n" "duplicate definition of f");
  it "should resolve record constructors in a signed let by their domains"
    (fun () ->
      let source ?(other = "") signature pattern argument =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_)
data Other : Set where
  _,_ : Bool → Bool → Other
Pair : Set → Set
Pair A = Σ Bool (λ _ → A)
%s
test : Bool
test =
  let f : %s → Bool
      f %s = x
  in f %s
|}
          other signature pattern argument
      in
      let alt =
        {|record Alt : Set where
  constructor _,_
  field l r : Bool|}
      in
      let pair ?other domain =
        source ?other domain "(x , y)" "(true , false)"
      in
      let nested domain =
        source ~other:alt domain "(x , y , z)" "(false , true , false)"
      in
      accepts ~bare:true (pair "Pair Bool");
      accepts ~bare:true (pair ~other:alt "Alt");
      accepts ~bare:true (nested "Pair Alt");
      rejects ~bare:true (pair "Other") "incomplete pattern matching";
      rejects ~bare:true (nested "Pair Other") "incomplete pattern matching";
      rejects ~bare:true (pair "_") "not a defined datatype";
      rejects ~bare:true
        (source "Pair Bool" "(true , x)" "(true , false)")
        "a let-bound function can match only on a record constructor";
      accepts ~bare:true
        (pair ~other:"ordinary : Other → Bool\nordinary (x , y) = x" "Pair Bool"));
  it "should read an unsigned let function as a lambda" (fun () ->
      accepts
        {|
record Pair : Set where
  constructor pair
  field first second : ℕ

open import Agda.Builtin.Sigma using (Σ; _,_)

sum : ℕ
sum =
  let add _ a = a + 1
      shift {n} m = n + m
      both (pair a b) = a + b
      pick ⦃ n ⦄ = n
      split (a , b) = a * b
  in add zero 1 + shift {2} 3 + both (pair 4 5)
     + pick ⦃ 6 ⦄ + split (7 , 8)

proof : sum ≡ 78
proof = refl
|};
      rejects "x : ℕ\nx = let f zero = 1 in f 0\n"
        "a let-bound function can match only on a record constructor";
      rejects "x : ℕ\nx = let f {n = m} = m in f {n = 1}\n"
        "not a valid let binding";
      rejects "x : ℕ\nx = let f x = f x in f 0\n" "not in scope: f";
      rejects
        {|
record P : Set where
  constructor _,_
  field first second : ℕ
infixr 5 _,_
infixr 4 _⊕_
_⊕_ : ℕ → ℕ → ℕ
a ⊕ b = a
x : ℕ
x = let a ⊕ b , c = a in 0
|}
        "not a valid let binding";
      rejects "x : ℕ\nx = let f x = 1 in f\n" "!=<");
  it "should reject constructor matching in adjacent inferred lets" (fun () ->
      rejects "x : ℕ\nx = let f zero = 1\n        f (suc n) = n\n    in f 2\n"
        "a let-bound function can match only on a record constructor")
