let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should exclude a rigid family that contradicts the expected result"
    (fun () ->
      let source signature =
        {|{-# OPTIONS --erasure #-}
module agen where
data N : Set where z : N
data S (@0 n : N) : Set where a : S n
data R (@0 i j : N) : Set where c : R i j
postulate F : N → N → N
mk : ∀ {@0 i x} → S i → R (F i x) i
mk _ = c
record Global : Set where
  field n : N
module _ {{@0 g : Global}} where
  data T (@0 a : N) : Set where tt : T a
  record Substitute (t : @0 N → Set) : Set where
    field subst : ∀ {@0 α β} → R α β → t α → t β
  open Substitute {{...}} using (subst)
  instance
    fooS : Substitute T
    fooS .subst c tt = tt
  variable
    t : @0 N → Set
    @0 x α : N
  foo : |}
        ^ signature ^ "\n  foo r = subst (mk r)\n"
      in
      let family = "S α → t (F α x) → t α" in
      let local = "{{ Substitute t }} → " in
      accepts ~bare:true (source (local ^ family));
      accepts ~bare:true (source "S α → T (F α x) → T α");
      rejects ~bare:true (source family) "No instance";
      rejects ~bare:true (source (local ^ local ^ family)) "candidates _, _";
      rejects ~bare:true (source (local ^ "S α → t (F α x) → N")) "No instance");
  let numbers =
    {|
instance
  numbers : Number Nat
  numbers = record { Constraint = λ _ → ⊤ ; fromNat = λ n → n }
|}
  in
  let indexed instance_ =
    {|
open import Agda.Builtin.Nat
open import Agda.Builtin.FromNat
open import Agda.Builtin.Unit
|}
    ^ instance_
    ^ {|
Family : Nat → Set
Family zero = Nat
Family (suc n) = Nat → Nat
|}
  in
  it "should replay the first instance that assigns an older index" (fun () ->
      (* A second Nat branch prevents family inversion from selecting zero
         before comparison wakes the postponed equation. *)
      let zero = "  cz : C zero\n  cz = z\n" in
      let one = "  cs : C (suc zero)\n  cs = s\n" in
      let source ?(other = "Bool") choices =
        {|open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
data C : Nat → Set where
  z : C zero
  s : C (suc zero)
instance
|}
        ^ choices ^ {|F : Nat → Set
F zero = Nat
F (suc zero) = |} ^ other
        ^ {|
F (suc (suc _)) = Nat
run : {n : Nat} → F n → {{C n}} → Nat
run {n} _ = n
test : Nat
test = run zero
|}
      in
      accepts ~bare:true (source (zero ^ one));
      accepts ~bare:true (source (one ^ zero));
      rejects ~bare:true (source one) "No instance of type";
      rejects ~bare:true
        (source ~other:"Nat" (zero ^ one))
        "Resolve instance argument");
  it "should select the overloaded constructor of an indexed family" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source index =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.FromNat
open import Agda.Builtin.Unit
|}
        ^ numbers
        ^ {|
data Left : Set where
  box : Nat → Left
data Right : Set where
  box : ⊤ → Right
Family : Nat → Set
Family zero = Left
Family (suc _) = Right
pick : (n : Nat) → Family n → Nat
pick n x = n
test : Nat
test = pick |}
        ^ index ^ " (box zero)\n"
      in
      accepts ~bare:true ~options (source "0");
      rejects ~bare:true ~options (source "1") "Nat !=< ⊤");
  it "should wait for a lambda domain that may supply an instance field"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source index argument =
        indexed numbers
        ^ {|
open import Agda.Builtin.Cubical.Path
indexed : (n : Nat) → Family n
indexed zero = zero
indexed (suc n) = suc
use : {A : Set₁} (f : A → Nat) (x : A) → f x ≡ f x
use f x i = f x
record Alternative : Set₁ where
  field
    {{other}} : Number Nat
alternative : Alternative
alternative = record { other = record { Constraint = λ _ → ⊤ ; fromNat = λ _ → zero } }
test : (n : Nat) → suc zero ≡ suc zero
test n = use (λ _ → indexed |}
        ^ index ^ " zero) " ^ argument ^ "\n"
      in
      accepts ~bare:true ~options (source "(2 + n)" "Nat");
      rejects ~bare:true ~options (source "0" "Nat")
        "Nat is not a function type";
      rejects ~bare:true ~options
        (source "(2 + n)" "alternative")
        "is not a function type");
  it "should resolve a numeral instance before projecting its indexed result"
    (fun () ->
      let source ?(other = "") instance_ n =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.FromNat
open import Agda.Builtin.Unit
open import Agda.Builtin.Sigma
|}
        ^ instance_
        ^ {|
Family : Nat → Set
Family zero = Σ Nat (λ _ → Nat → Nat)
Family (suc n) = Nat
value : (n : Nat) → Family n
value zero = zero , suc
value (suc n) = n
|}
        ^ other ^ "\ntest : Nat\ntest = value " ^ n ^ " .snd zero\n"
      in
      let other = {|
record Other : Set where
  field snd : Nat
open Other
|} in
      let shifted =
        {|
instance
  numbers : Number Nat
  numbers = record { Constraint = λ _ → ⊤ ; fromNat = λ n → suc n }
|}
      in
      accepts ~bare:true (source numbers "0");
      accepts ~bare:true (source ~other numbers "0");
      rejects ~bare:true (source numbers "1") "snd is not a field of Nat";
      rejects ~bare:true (source shifted "0") "snd is not a field of Nat";
      rejects ~bare:true (source "" "0") "No instance of type");
  it "should resolve a numeral instance before applying its indexed result"
    (fun () ->
      let source instance_ n =
        indexed instance_
        ^ {|
apply : (n : Nat) → Family n
apply zero = zero
apply (suc n) = suc

test : Nat
test = apply |}
        ^ n ^ " zero\n"
      in
      accepts ~bare:true (source numbers "1");
      rejects ~bare:true (source numbers "0") "Nat is not a function type";
      rejects ~bare:true (source "" "1") "No instance of type");
  it "should resolve an instance before splitting a projected field type"
    (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let source instances clauses =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
data Evidence (x : Nat) : Set where
  proof : Nat → Evidence x
data Answer {A : Set} (R : A → Set) (x : A) : Set where
  yes : R x → Answer R x
  no : Answer R x
record Ask (A : Set) : Set₁ where
  field
    Test : A → Set
    ask : (x : A) → Answer Test x
open Ask {{...}}
on : {A : Set} → A → (A → Nat) → Nat
on x f = f x
|}
        ^ instances ^ "\nresult : Nat → Nat\nresult n = on (ask n) λ { "
        ^ clauses ^ " }\n"
      in
      let nat =
        {|
instance
  nat : Ask Nat
  nat = record { Test = Evidence ; ask = λ x → yes (proof x) }
|}
      in
      let other =
        {|
instance
  other : Ask Nat
  other = record { Test = λ _ → Bool ; ask = λ _ → no }
|}
      in
      let first = "(yes (proof k)) → " in
      let clauses = first ^ "k ; no → zero" in
      let reject instances clauses reason =
        rejects ~bare:true ~options (source instances clauses) reason
      in
      accepts ~bare:true ~options (source nat clauses);
      reject nat (first ^ "true ; no → zero") "Bool !=< Nat";
      reject nat (first ^ "k") "incomplete pattern matching";
      reject other clauses "incomplete pattern matching";
      reject "" clauses "No instance of type Ask Nat";
      reject (nat ^ other) clauses "cannot match on a value of type");
  it "should resolve the instance blocking a lambda's expected type" (fun () ->
      let source instance_ n =
        indexed instance_
        ^ {|
use : (n : Nat) → Family n → Nat
use zero x = x
use (suc n) f = f zero

test : Nat
test = use |}
        ^ n ^ " (λ x → x)\n"
      in
      accepts ~bare:true (source numbers "1");
      rejects ~bare:true (source numbers "0")
        "a lambda cannot have the type Nat";
      rejects ~bare:true (source "" "1") "No instance of type");
  it "should wait for the outer domain before searching under a lambda"
    (fun () ->
      let source instances type_ result =
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (Bool)

data Code : Set₁ where
  arr : (A : Set) → (A → Set) → Code
|}
        ^ instances
        ^ {|
El : Code → Set
El (arr A B) = (x : A) → B x

use : {{c : Code}} → El c → El c
use f = f

ex : |}
        ^ type_ ^ "\nex = use (λ x → use (λ y → " ^ result ^ "))\n"
      in
      let arrow =
        {|
instance
  arrow : {A : Set} {B : A → Set} → Code
  arrow {A} {B} = arr A B
|}
      in
      let both =
        arrow ^ {|
instance
  extra : Code
  extra = arr Nat (λ _ → Nat)
|}
      in
      let ty = "Nat → Bool → Nat" in
      accepts ~bare:true (source arrow ty "x");
      accepts ~bare:true (source arrow "Nat → Bool → Bool" "y");
      rejects ~bare:true (source arrow ty "y") "Bool !=< Nat";
      rejects ~bare:true (source arrow "Nat → Nat" "x") "!=<";
      rejects ~bare:true (source "" ty "x") "No instance of type Code";
      rejects ~bare:true (source both ty "x") "Resolve instance argument");
  it "should recover the next binder from this application's instance index"
    (fun () ->
      let source witness ty =
        {|{-# OPTIONS --safe #-}
module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
Fn : Bool → Set → Set
Fn true X = X → X
Fn false X = X

record C (b : Bool) (F X : Set) : Set where
  field _#_ : F → Fn b X
open C ⦃ ... ⦄ using (_#_)

test : {F X : Set} → |}
        ^ witness ^ "F → " ^ ty ^ " → " ^ ty ^ "\ntest f x = f # x\n"
      in
      let witness = "⦃ C true F X ⦄ → " in
      accepts ~bare:true (source witness "X");
      rejects ~bare:true (source witness "F") "F !=< X";
      rejects ~bare:true (source "" "X") "No instance of type C";
      rejects ~bare:true
        (source "⦃ C false F X ⦄ → " "X")
        "X is not a function type";
      rejects ~bare:true
        (source "⦃ l r : C true F X ⦄ → " "X")
        "Resolve instance argument");
  it "should resolve the instance that exposes a pattern lambda's next binder"
    (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let source instances clauses =
        {|open import Agda.Builtin.Nat
data Tag : Set where
  point arrow : Tag
Family : Tag → Set
Family point = Nat
Family arrow = Nat → Nat
use : {{t : Tag}} → Family t → Nat
use {{point}} x = x
use {{arrow}} f = f zero
|}
        ^ instances ^ "\ntest : Nat\ntest = use (λ where " ^ clauses ^ ")\n"
      in
      let select tag =
        "instance\n  selected : Tag\n  selected = " ^ tag ^ "\n"
      in
      let arrow = select "arrow" in
      let clauses = "zero → zero ; (suc n) → n" in
      let reject instances clauses reason =
        rejects ~bare:true ~options (source instances clauses) reason
      in
      accepts ~bare:true ~options (source arrow clauses);
      reject arrow "zero → zero" "incomplete pattern matching";
      reject arrow "zero → zero ; (suc n) → suc" "Nat → Nat !=< Nat";
      reject (select "point") clauses "the remaining type is Nat";
      reject "" clauses "No instance of type Tag";
      reject
        (arrow ^ "  other : Tag\n  other = point\n")
        clauses "too many arguments");
  it "should infer instance parameters from the result before splitting"
    (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let source rhs =
        {|open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data Shape : Nat → Set₁ where
  nullary : Set → Shape 0
  unary : Set → Shape 1
instance
  selected : {A : Set} → Shape 1
  selected {A} = unary A
El : {n : Nat} → Shape n → Set
El (nullary A) = A
El (unary A) = A → A
Rel : {n : Nat} → (s : Shape n) → El s → El s → Set
Rel (nullary A) f g = f ≡ g
Rel (unary A) f g = (x : A) → f x ≡ g x
module M (ext : (n : Nat) {{s : Shape n}} {f g : El s} → Rel s f g → f ≡ g) where
  test : suc ≡ |}
        ^ rhs ^ {|
  test = ext 1 (λ where zero → refl ; (suc n) → refl)
|}
      in
      accepts ~bare:true ~options (source "suc");
      rejects ~bare:true ~options (source "(λ x → x)") "!=<");
  it "should use the computed numeral for clause inversion" (fun () ->
      let source instance_ step result =
        indexed instance_
        ^ {|
open import Agda.Builtin.Equality
rem : Nat → Nat → Nat
rem x zero = 0
rem x (suc n) = |}
        ^ step ^ "\ntest : (x n : Nat) → rem x _ ≡ " ^ result
        ^ "\ntest x n = refl\n"
      in
      let helper = "mod-helper zero n x n" in
      accepts ~bare:true (source numbers helper helper);
      rejects ~bare:true (source numbers helper "zero") "unsolved metavariable";
      let shifted =
        {|
instance
  numbers : Number Nat
  numbers = record { Constraint = λ _ → ⊤ ; fromNat = λ n → suc n }
|}
      in
      accepts ~bare:true (source shifted "zero" "suc zero");
      rejects ~bare:true
        (source shifted helper "suc zero")
        "unsolved metavariable");
  it "should compare constant instance witnesses and check the chosen premises"
    (fun () ->
      let prefix =
        {|data C (A B : Set) : Set where trust other : C A B
instance
|}
      in
      let fn premise =
        "  fn : " ^ premise
        ^ "{A B D E : Set} → {{C A B}} → {{C D E}} → C (B → D) (A → E)\n"
        ^ "  fn = trust\n"
      in
      let same witness =
        "  same : {A : Set} → C A A\n  same = " ^ witness ^ "\n"
      in
      let goal =
        {|
pick : {A B : Set} → {{C A B}} → A → C A B
pick {{p}} _ = p
data Tag (n : ℕ) : Set where tag : Tag n
identity : {n : ℕ} → ℕ → Tag n → Tag n
identity _ t = t
check : {n : ℕ} → C (ℕ → Tag n → Tag n) (ℕ → Tag n → Tag n)
check = pick identity
|}
      in
      accepts (prefix ^ fn "" ^ same "trust" ^ goal);
      accepts (prefix ^ same "trust" ^ fn "" ^ goal);
      rejects (prefix ^ fn "" ^ same "other" ^ goal) "candidates fn, same";
      let missing = fn "{{C ℕ (ℕ → ℕ)}} → " in
      rejects (prefix ^ missing ^ same "trust" ^ goal) "No instance of type C";
      accepts (prefix ^ same "trust" ^ missing ^ goal));
  it "should not use an erased local instance at run time" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let class_ = "record C : Set where\n  field val : ℕ\nopen C {{...}}\n" in
      accepts ~options
        (class_ ^ "f : {{@0 c : C}} → ℕ\nf = 0\n\ng : {{c : C}} → ℕ\ng = val\n");
      rejects ~options
        (class_ ^ "f : {{@0 c : C}} → ℕ\nf = val\n")
        "No instance of type";
      let erased =
        class_ ^ "instance\n  @0 c : C\n  c = record { val = 0 }\n"
      in
      accepts ~options (erased ^ "@0 g : ℕ\ng = val\n");
      rejects ~options (erased ^ "g : ℕ\ng = val\n") "[MetaErasedSolution]";
      rejects ~options
        (erased
       ^ "instance\n  d : C\n  d = record { val = 1 }\ng : ℕ\ng = val\n")
        "candidates c, d";
      rejects ~options
        (class_ ^ "instance\n  postulate @0 c : C\ng : ℕ\ng = val\n")
        "[MetaErasedSolution]";
      rejects ~options
        (class_ ^ "postulate\n  instance @0 c : C\ng : ℕ\ng = val\n")
        "[MetaErasedSolution]");
  it "should accept erased instance definitions only for compile-time uses"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let prefix =
        {|
record C : Set where
  field val : ℕ
open C {{...}}
use : {{@0 c : C}} → ℕ
use = 1
|}
      in
      let local body =
        prefix ^ "f : ℕ\nf = " ^ body
        ^ "\n\
          \  where\n\
          \    instance\n\
          \      @0 c : C\n\
          \      c = record { val = 2 }\n"
      in
      accepts ~options (local "use");
      rejects ~options (local "val") "[MetaErasedSolution]";
      let projection =
        prefix
        ^ "record R : Set where\n\
          \  constructor mk\n\
          \  field @0 {{c}} : C\n\
           f : R → ℕ\n"
      in
      accepts ~options (projection ^ "f r = use\n");
      accepts ~options (projection ^ "f = λ (mk {{z}}) → use\n");
      rejects ~options (projection ^ "f r = val\n") "[MetaErasedSolution]";
      rejects ~options
        (projection ^ "f = λ (mk {{z}}) → val\n")
        "[MetaErasedSolution]";
      rejects ~options
        (projection ^ "f = λ (mk {{z}}) → C.val z\n")
        "[DefinitionIsErased]");
  it
    "should check an erased where helper inside an instance at its own quantity"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let source =
        {|
record Box : Set where
  field value : ℕ
open Box ⦃...⦄
make : (@0 n : ℕ) → Box
make _ = record { value = 1 }
instance
  one : Box
|}
      in
      let helper = "    where\n      @0 helper : ℕ\n      helper = 2\n" in
      accepts ~options
        (source ^ "  one = make helper\n" ^ helper
       ^ "proof : value ≡ 1\nproof = refl\n");
      rejects ~options
        (source ^ "  one = record { value = helper }\n" ^ helper)
        "[DefinitionIsErased]";
      rejects ~options
        (source
       ^ {|
  one = record { value = k }
    where
      get : ⦃ ℕ ⦄ → ℕ
      get ⦃ n ⦄ = n
      instance
        @0 helper : ℕ
        helper = 2
      k : ℕ
      k = get
|}
        )
        "[MetaErasedSolution]");
  it "should search for a trailing erased instance in compile-time mode"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let family = {|@0 P : ℕ → Set
P zero = Bool
P (suc _) = ℕ
|} in
      let copy = "copy : (n : ℕ) → @0 ⦃ P n ⦄ → ℕ\n" in
      List.iter
        (fun binder ->
          let declarations =
            family ^ "read : (n : ℕ) → " ^ binder ^ " → ℕ\nread n = n\n"
          in
          accepts ~options (declarations ^ copy ^ "copy n = suc (read n)\n");
          rejects ~options
            (declarations ^ "missing : (n : ℕ) → ℕ\nmissing n = read n\n")
            "No instance of type P n")
        [ "@0 ⦃ P n ⦄"; ".⦃ @0 p : P n ⦄" ];
      rejects ~options
        {|
P : ℕ → Set
P zero = Bool
P (suc _) = ℕ
read : (n : ℕ) → @0 ⦃ P n ⦄ → ℕ
read n = n
runtime : (n : ℕ) → ⦃ P n ⦄ → ℕ
runtime n = n
copy : (n : ℕ) → @0 ⦃ P n ⦄ → ℕ
copy n = read n + runtime n
|}
        "No instance of type P n");
  it "should use each candidate's quantity for its prerequisites" (fun () ->
      let source quantity =
        {|
record D (n : ℕ) : Set where
  field key : ℕ
record E (n : ℕ) : Set where
  field value : ℕ
instance
  derive : {n : ℕ} → |}
        ^ quantity
        ^ {|⦃ D n ⦄ → E n
  derive {n} = record { value = n }
get : (n : ℕ) → ⦃ E n ⦄ → ℕ
get n ⦃ e ⦄ = E.value e
copy : (n : ℕ) → @0 ⦃ D n ⦄ → ℕ
copy n = get n
|}
      in
      List.iter
        (fun extra ->
          let options = "{-# OPTIONS --erasure " ^ extra ^ " #-}\n" in
          accepts ~options (source "@0 ");
          rejects ~options (source "") "No instance of type")
        [ ""; "--backtracking-instance-search" ]);
  it "should compare dependent instance witnesses at the goal type" (fun () ->
      let source ~irrelevant flag =
        {|
open import Agda.Builtin.Bool using (Bool; false; true)

data Void : Set where

record Empty : Set where
  field |}
        ^ irrelevant
        ^ {|empty : Void

data Unit : Set where unit : Unit

Holds : Bool → Set
Holds false = Empty
Holds true = Unit

record Witness (P : Set) : Set where
  field
    prove : P → P
    flag : Bool

open Witness ⦃...⦄ using (prove)

instance
  direct : Witness Empty
  direct .Witness.prove = λ ()
  direct .Witness.flag = false

  byTable : {b : Bool} → Witness (Holds b)
  byTable {false} .Witness.prove x = x
  byTable {true} .Witness.prove x = x
  byTable .Witness.flag = |}
        ^ flag ^ {|

choose : Empty → Empty
choose = prove
|}
      in
      let options = "{-# OPTIONS --safe #-}\n" in
      accepts ~bare:true ~options (source ~irrelevant:"." "false");
      rejects ~bare:true ~options
        (source ~irrelevant:"." "true")
        "candidates direct, byTable";
      rejects ~bare:true ~options
        (source ~irrelevant:"" "false")
        "candidates direct, byTable");
  it "should respect erasure when filling an omitted instance field" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let pack quantity =
        {|
record D (n : ℕ) : Set where
  field key : ℕ
record Box (n : ℕ) : Set where
  field
    |}
        ^ quantity
        ^ {|⦃ proof ⦄ : D n
    result : ℕ
pack : (n : ℕ) → @0 ⦃ D n ⦄ → Box n
pack n = record { result = n }
|}
      in
      accepts ~options (pack "@0 ");
      rejects ~options (pack "") "No instance of type D n")
