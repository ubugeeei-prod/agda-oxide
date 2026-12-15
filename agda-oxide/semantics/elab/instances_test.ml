let describe, assert_eq, equal_int = Test.(describe, assert_eq, equal_int)
let accepts, prelude, rejects = Source_cases.(accepts, prelude, rejects)

let () =
  describe "instances" @@ fun it ->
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
      rejects ~options (pack "") "No instance of type D n");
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
        "No instance of type Permit");
  let classes =
    {|
it : {A : Set} → {{A}} → A
it {{x}} = x

record Eq (A : Set) : Set where
  field eq : A → A → Bool

_==_ : {A : Set} {{_ : Eq A}} → A → A → Bool
_==_ {{e}} = Eq.eq e

_&&_ : Bool → Bool → Bool
false && _ = false
true && y = y

eqListBy : {A : Set} → {{Eq A}} → List A → List A → Bool
eqListBy [] [] = true
eqListBy (x ∷ xs) (y ∷ ys) = (x == y) && eqListBy xs ys
eqListBy _ _ = false

instance
  eqNat : Eq ℕ
  eqNat = record { eq = Agda.Builtin.Nat._==_ }
|}
  in
  it "should search once the expected type fixes the goal" (fun () ->
      accepts
        (classes
       ^ {|
chosen : Eq ℕ
chosen = it

same : (1 == 1) ≡ true
same = refl
|}));
  it "should fill the instance arguments of a candidate recursively" (fun () ->
      let lists =
        {|
instance
  eqList : {A : Set} → {{Eq A}} → Eq (List A)
  eqList = record { eq = eqListBy }
|}
      in
      accepts
        (classes ^ lists
       ^ {|
different : ((1 ∷ 2 ∷ []) == (1 ∷ [])) ≡ false
different = refl
|});
      rejects
        (classes ^ lists
       ^ {|
wrong : ((1 ∷ 2 ∷ []) == (1 ∷ 2 ∷ [])) ≡ false
wrong = refl
|})
        "!=<");
  it "should reject a goal that two candidates solve" (fun () ->
      rejects
        (classes
       ^ {|
instance
  eqNat′ : Eq ℕ
  eqNat′ = record { eq = λ _ _ → true }

choice : Bool
choice = 1 == 2
|}
        )
        "Resolve instance argument");
  it "should cut off a looping candidate at the search depth" (fun () ->
      rejects
        (classes
       ^ {|
postulate X : Set

instance
  loop : {A : Set} → {{Eq A}} → Eq A
  loop {{e}} = e

needed : Eq X
needed = it
|}
        )
        "instance search depth exhausted");
  it "should charge fields duplicated by recursive instance trials" (fun () ->
      let check max_steps child =
        let source =
          Printf.sprintf
            {|{-# OPTIONS --backtracking-instance-search --instance-search-depth=12 #-}
module Demo where

data Tree : Set where
  leaf : Tree
  wrap : Tree → Tree
  fork : Tree → Tree → Tree

data C (t : Tree) : Set where
  witness : C t

instance
  loop : ∀ {t} → {{_ : C (wrap %s)}} → C (wrap t)
  loop = witness

run : ∀ {t} → {{_ : C t}} → Tree
run {t} = t

test : Tree
test = run {wrap _}
|}
            child
        in
        Result.get_error
          (Check.run ~max_steps ~path:"Demo.agda" (Source.of_string source))
      in
      let depth diagnostic =
        assert_eq ~expected:Check.Typing diagnostic.Check.kind;
        Test.require
          (String.starts_with ~prefix:"instance search depth exhausted"
             diagnostic.message)
          diagnostic.message
      in
      depth (check 1_000 "t");
      assert_eq ~expected:Check.Resource (check 1_000 "(fork t t)").kind;
      depth (check 100_000 "(fork t t)"));
  it "should never use an instance that takes an explicit argument" (fun () ->
      rejects
        (classes
       ^ {|
instance
  constant : Bool → Eq Bool
  constant b = record { eq = λ _ _ → b }

used : Eq Bool
used = it
|}
        )
        "No instance of type");
  let overlap pragmas =
    classes
    ^ {|
postulate
  C : Set → Set → Set
  instance
    CIa : {a : Set} → C ℕ a
    CaI : {a : Set} → C a ℕ
|}
    ^ pragmas ^ {|
pick : C ℕ ℕ
pick = it
|}
  in
  it "should resolve overlap only as the overlap pragmas allow" (fun () ->
      rejects (overlap "") "Resolve instance argument";
      rejects (overlap "{-# OVERLAPS CIa CaI #-}\n") "Resolve instance argument";
      accepts (overlap "{-# OVERLAPS CIa #-}\n{-# INCOHERENT CaI #-}\n");
      let general =
        classes
        ^ {|
postulate
  D : Set → Set
  instance
    anything : {a : Set} → D a
    numbers : D ℕ
|}
      in
      rejects (general ^ "pick : D ℕ\npick = it\n") "Resolve instance argument";
      accepts
        (general ^ "{-# OVERLAPPABLE anything #-}\npick : D ℕ\npick = it\n"));
  it "should distinguish a postulated type constructor from a datatype"
    (fun () ->
      let map = "postulate Map : Set → Set → Set\n" in
      let instances =
        {|
record Foldable (T : Set → Set) : Set₁ where
  field test : {A : Set} → A → T A → Bool
open Foldable ⦃...⦄
instance
  list : Foldable List
  list = record { test = λ _ _ → true }
  table : {K : Set} → Foldable (Map K)
  table = record { test = λ _ _ → false }
|}
      in
      let on_list =
        {|
onList : {K : Set} → K → List K → Bool
onList key items = test key items
|}
      in
      accepts
        (map ^ instances ^ on_list
       ^ {|
onMap : {K A : Set} → A → Map K A → Bool
onMap value items = test value items
list-result : {K : Set} (x : K) (xs : List K) → onList x xs ≡ true
list-result x xs = refl
map-result : {K A : Set} (x : A) (xs : Map K A) → onMap x xs ≡ false
map-result x xs = refl
|}
        );
      rejects
        (map ^ instances
       ^ "  other : Foldable List\n  other = record { test = λ _ _ → false }\n"
       ^ on_list)
        "candidates list, other";
      rejects ~options:"{-# OPTIONS --rewriting #-}\n"
        (map
       ^ {|
open import Agda.Builtin.Equality.Rewrite
postulate collapse : (A : Set) → Map Bool A ≡ List A
{-# REWRITE collapse #-}
|}
       ^ instances ^ on_list)
        "candidates list, table");
  (* Conformance with InstanceExamples in instances.agda (record 0487), on
     cases where its order-independent rule and Agda's incremental overlap
     resolution agree: an overlapping candidate wins in either declaration
     order, and does not settle two other candidates that both fit. *)
  it "should choose instances as the instance choice model in either order"
    (fun () ->
      let declare candidates =
        classes ^ "postulate\n  D : Set → Set\n  instance\n" ^ candidates
        ^ "{-# OVERLAPPABLE anything #-}\npick : D ℕ\npick = it\n"
      in
      let anything = "    anything : {a : Set} → D a\n" in
      let numbers = "    numbers : D ℕ\n" in
      accepts (declare (anything ^ numbers));
      accepts (declare (numbers ^ anything));
      rejects
        (declare (anything ^ numbers ^ "    others : D ℕ\n"))
        "Resolve instance argument");
  it "should depend on the order as the overlap insertion model does" (fun () ->
      (* [OverlapExamples] in instances.agda (decision 0502): the overlap
         relation is not transitive here, and pinned Agda 2.8.0 accepts
         five declaration orders but reports the sixth ambiguous. *)
      let declare candidates =
        classes ^ "postulate\n  D : Set → Set\n  instance\n"
        ^ String.concat "" candidates
        ^ "{-# OVERLAPS middle #-}\npick : D (D ℕ)\npick = it\n"
      in
      let most = "    most : D (D ℕ)\n" in
      let middle = "    middle : {a : Set} → D (D a)\n" in
      let anything = "    anything : {a : Set} → D a\n" in
      List.iter
        (fun order -> accepts (declare order))
        [
          [ most; middle; anything ];
          [ most; anything; middle ];
          [ middle; most; anything ];
          [ middle; anything; most ];
          [ anything; middle; most ];
        ];
      rejects (declare [ anything; most; middle ]) "Resolve instance argument");
  it "should resolve every small overlap relation as the insertion model does"
    (fun () ->
      (* [OverlapInsertion.resolve] in instances.agda (decision 0502),
         transcribed clause by clause. The relations range over every
         irreflexive and asymmetric overlap relation and every overlapping
         flag on up to five candidates, so every declaration order of
         those candidates is covered too. *)
      let model ~overlaps ~overlapping candidates =
        let retire keep older (items, guards) =
          if keep then (items, guards) else (items, older :: guards)
        in
        let dropped stop guards newer olds =
          if stop then (olds, guards)
          else
            (List.filter (fun x -> not (overlaps newer x)) olds, newer :: guards)
        in
        let rec insert_new guards newer = function
          | [] -> ([ newer ], guards)
          | older :: olds ->
              let rest () = insert_new guards newer olds in
              if overlaps newer older then
                retire
                  ((not (overlapping newer)) && overlapping older)
                  older (rest ())
              else if overlaps older newer then
                dropped
                  (overlapping older || not (overlapping newer))
                  guards newer (older :: olds)
              else
                let items, guards = rest () in
                (older :: items, guards)
        in
        let insert newer (items, guards) =
          if List.exists (fun g -> overlaps g newer) guards then (items, guards)
          else insert_new guards newer items
        in
        fst (List.fold_right insert candidates ([], []))
      in
      let ticks = ref 0 in
      let cases = ref 0 in
      for size = 1 to 5 do
        let candidates = List.init size Fun.id in
        let pairs =
          List.concat_map
            (fun i ->
              List.filter_map
                (fun j -> if i < j then Some (i, j) else None)
                candidates)
            candidates
        in
        let relations = List.fold_left (fun count _ -> count * 3) 1 pairs in
        for relation = 0 to relations - 1 do
          let table = Array.make_matrix size size false in
          ignore
            (List.fold_left
               (fun code (i, j) ->
                 (match code mod 3 with
                 | 1 -> table.(i).(j) <- true
                 | 2 -> table.(j).(i) <- true
                 | _ -> ());
                 code / 3)
               relation pairs);
          let overlaps newer older = table.(newer).(older) in
          for flags = 0 to (1 lsl size) - 1 do
            let overlapping c = flags land (1 lsl c) <> 0 in
            incr cases;
            assert_eq
              ~expected:(model ~overlaps ~overlapping candidates)
              (Instances.insert_overlapping ~overlaps ~overlapping
                 ~tick:(fun () -> incr ticks)
                 candidates)
          done
        done
      done;
      equal_int ~expected:1_901_462 !cases;
      equal_int ~expected:9_495_170 !ticks);
  it
    "should open modules inside instance blocks without registering their names"
    (fun () ->
      let source =
        {|
record Box : Set where
  field value : ℕ
read : ⦃ Box ⦄ → ℕ
read ⦃ box ⦄ = Box.value box
|}
      in
      accepts
        (source
       ^ {|
instance
  open Box renaming (value to v)
  one : Box
  one .v = 1
proof : read ≡ 1
proof = refl
outside : v one ≡ 1
outside = refl
|}
        );
      let local =
        source
        ^ {|
local : ℕ
local =
  let instance
        open Box
        b : Box
        b = record { value = 2 }
  in read
proof : local ≡ 2
proof = refl
|}
      in
      accepts local;
      rejects (local ^ "leak : ℕ\nleak = read\n") "No instance of type Box";
      rejects
        (source
       ^ {|
module M where
  one : Box
  one = record { value = 1 }
instance
  open M
  b : Bool
  b = true
bad : ℕ
bad = read
|}
        )
        "No instance of type Box";
      rejects
        (source ^ "instance\n  open Missing\n  one : Box\n  one .value = 1\n")
        "no module Missing in scope");
  it "should check instance postulates in source order" (fun () ->
      let source =
        {|
record Box : Set where
  field value : ℕ
read : ⦃ Box ⦄ → ℕ
read ⦃ box ⦄ = Box.value box
module M where
  C : Set
  C = Box
instance
|}
      in
      accepts (source ^ "  open M\n  postulate one : C\ngood : ℕ\ngood = read\n");
      rejects (source ^ "  postulate one : C\n  open M\n") "not in scope: C";
      rejects
        (source
       ^ "  offered : Box\n  offered = later\n  postulate later : Box\n")
        "not in scope: later");
  it "should open a module without registering its values as instances"
    (fun () ->
      let modules =
        [
          ( "Choices",
            {|module Choices where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
plain : Nat
plain = 2
|}
          );
        ]
      in
      let body =
        {|instance
  open import Choices
  yes : Bool
  yes = true

get : {A : Set} → {{A}} → A
get {{x}} = x

answer : Bool
answer = get

example : ℕ
example = plain
|}
      in
      accepts ~modules body;
      rejects ~modules (body ^ "bad : ℕ\nbad = get\n") "No instance of type";
      rejects ~modules "instance\n  v : ℕ\n  v = plain\n  open import Choices\n"
        "not in scope: plain");
  it "should register opaque instances without revealing their bodies"
    (fun () ->
      let source unfolding target =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
instance opaque
  choice : Bool
  choice = true
get : {{b : Bool}} → Bool
get {{b}} = b
same : get ≡ choice
same = refl
instance opaque
  %s
  proof : choice ≡ %s
  proof = refl
|}
          unfolding target
      in
      let visible = source "unfolding choice" in
      accepts ~bare:true (visible "true");
      rejects ~bare:true (visible "false") "true ≡ true !=< true ≡ false";
      rejects ~bare:true (source "" "true") "choice ≡ choice !=< choice ≡ true";
      rejects ~bare:true
        (visible "true" ^ "outside : get ≡ true\noutside = refl\n")
        "choice ≡ choice !=< choice ≡ true");
  it "should name the forms of an instance block that are not supported"
    (fun () ->
      (* Pinned Agda accepts an anonymous instance with a signature, as
         agx now does, and a definition whose signature is outside the
         block, which agx refuses as unsupported rather than checking it
         differently. *)
      accepts "instance\n  _ : ℕ\n  _ = 0\n  _ : Bool\n  _ = true\n";
      rejects "k : ℕ\ninstance\n  k = 0\n"
        "unsupported: an instance with a signature outside its block";
      (* Pinned Agda warns that the block has no effect here. *)
      rejects "instance\n  data X : Set where\n"
        "unsupported: this declaration in an instance block");
  it "should use the instance fields of record variables" (fun () ->
      let generator =
        {|
record Positive (n : ℕ) : Set where
  field half : ℕ

record Generator : Set where
  field
    modulus : ℕ
    {{positive}} : Positive modulus

halve : (n : ℕ) {{_ : Positive n}} → ℕ
halve n {{p}} = Positive.half p

record Pair : Set where
  field
    left right : Generator
|}
      in
      accepts
        (generator
       ^ {|
use : Generator → ℕ
use g = halve (Generator.modulus g)

first : Pair → ℕ
first p = halve (Generator.modulus (Pair.left p))
|}
        );
      rejects
        (generator
       ^ {|
twice : (g : Generator) → {{Positive (Generator.modulus g)}} → ℕ
twice g = halve (Generator.modulus g)
|}
        )
        "Resolve instance argument");
  it "should search the instance arguments of candidates when backtracking"
    (fun () ->
      let membership =
        classes
        ^ {|
postulate
  _∈_ : {A : Set} (x : A) → List A → Set
  instance
    here : {A : Set} {x : A} {xs : List A} → x ∈ (x ∷ xs)
    there : {A : Set} {x y : A} {xs : List A} → {{x ∈ xs}} → x ∈ (y ∷ xs)

found : 3 ∈ (1 ∷ 2 ∷ 3 ∷ 4 ∷ [])
found = it
|}
      in
      rejects membership "Resolve instance argument";
      accepts ~options:"{-# OPTIONS --backtracking-instance-search #-}\n"
        membership;
      rejects ~options:"{-# OPTIONS --backtracking-instance-search #-}\n"
        (membership ^ "missing : 5 ∈ (1 ∷ [])\nmissing = it\n")
        "No instance of type");
  it "should search under the hidden binders of an instance goal" (fun () ->
      accepts
        {|
record Default (A : Set) : Set where
  field default : A

instance
  dFun : {A : Set} → Default (A → ℕ)
  dFun = record { default = λ _ → 1 }

use : {{d : {A : Set} → Default (A → ℕ)}} → ℕ
use {{d}} = Default.default (d {ℕ}) 0

hiddenGoal : use ≡ 1
hiddenGoal = refl
|});
  it "should preserve ambiguity under the hidden binders of a goal" (fun () ->
      rejects
        {|
record C (A : Set) : Set where
  field number : ℕ
instance
  a : {A : Set} → C A
  a = record { number = 0 }
  b : {A : Set} → C A
  b = record { number = 1 }
use : {{d : {A : Set} → C A}} → ℕ
use {{d}} = C.number (d {ℕ})
goal : ℕ
goal = use
|}
        "Resolve instance argument");
  it "should refuse an instance goal that has no class head" (fun () ->
      rejects "f : {{n : ℕ → ℕ}} → ℕ\nf {{n}} = n 0\ng : ℕ\ng = f\n"
        "instance search needs a goal whose type is a datatype, record, \
         postulate, or variable";
      rejects "f : {{s : Set}} → ℕ\nf = 0\ng : ℕ\ng = f\n"
        "instance search needs a goal whose type is a datatype, record, \
         postulate, or variable");
  it "should let each overlap pragma prefer the more specific instance"
    (fun () ->
      let overlapping =
        {|
record D (A : Set) : Set where
  field v : ℕ
it : {A : Set} → {{A}} → A
it {{x}} = x
instance
  general : {A : Set} → D A
  general = record { v = 0 }
  specific : D ℕ
  specific = record { v = 1 }
|}
      in
      List.iter
        (fun pragma ->
          accepts
            (overlapping ^ "{-# " ^ pragma
           ^ " specific #-}\n\
              pick : D.v (it {D ℕ}) ≡ 1\n\
              pick = refl\n\
              other : D.v (it {D Bool}) ≡ 0\n\
              other = refl\n"))
        [ "OVERLAPPING"; "OVERLAPS"; "INCOHERENT" ];
      accepts
        (overlapping
       ^ "{-# INCOHERENT general #-}\npick : D.v (it {D ℕ}) ≡ 1\npick = refl\n"
        ));
  it "should consider only unqualified instances when asked" (fun () ->
      let qualified =
        {|
record D (A : Set) : Set where
  field v : ℕ
it : {A : Set} → {{A}} → A
it {{x}} = x
module M where
  instance
    i : D ℕ
    i = record { v = 1 }

|}
      in
      let options = "{-# OPTIONS --no-qualified-instances #-}\n" in
      rejects ~options
        (qualified ^ "pick : D ℕ\npick = it\n")
        "No instance of type D";
      accepts ~options (qualified ^ "open M\npick : D ℕ\npick = it\n");
      accepts (qualified ^ "pick : D ℕ\npick = it\n"));
  it "should search for an erased instance argument when it is applied"
    (fun () ->
      let erased =
        {|
record D (A : Set) : Set where
  field v : ℕ
instance
  i : D ℕ
  i = record { v = 1 }
f : (A : Set) → .{{D A}} → ℕ
f _ = 0
g : ℕ
g = f ℕ
|}
      in
      accepts erased;
      rejects (erased ^ "h : ℕ\nh = f Bool\n") "No instance of type D Bool");
  it "should register postulated instances with their pragmas" (fun () ->
      let postulated pragma =
        classes ^ {|
postulate
  C : Bool → Set
  instance Ct : C true
|}
        ^ pragma
        ^ {|
  use : ∀ x → ⦃ _ : C x ⦄ → Set

_ : ⦃ local : ∀ {x} → C x ⦄ → Set
_ = use true
|}
      in
      (* A global candidate can overlap a local one, as in Agda's
         OverlapLocal1. *)
      accepts (postulated "  {-# OVERLAPPING Ct #-}\n");
      rejects (postulated "") "Resolve instance argument");
  it "should pick the first of overlapping instance fields" (fun () ->
      let fields overlap =
        classes
        ^ Printf.sprintf
            {|
record Ord (A : Set) : Set where
  field
    lt : A → A → Bool
    %s{{eqA}} : Eq A

record Num (A : Set) : Set where
  field
    fromNat : ℕ → A
    %s{{eqA}} : Eq A

test : {A : Set} {{OrdA : Ord A}} {{NumA : Num A}} → A → Bool
test {{o}} {{n}} x = (x == Num.fromNat n 3) && Ord.lt o x (Num.fromNat n 3)
|}
            overlap overlap
      in
      accepts (fields "overlap ");
      rejects (fields "") "Resolve instance argument";
      rejects
        (classes ^ "record R : Set where\n  field\n    overlap x : ℕ\n")
        "only instance fields can overlap");
  it "should fill omitted instance fields by search" (fun () ->
      let ord =
        classes
        ^ {|
record Ord (A : Set) : Set where
  field
    lt : A → A → Bool
    {{eqA}} : Eq A
|}
      in
      (* An instance of the block serves the definitions after it. *)
      accepts
        (ord
       ^ {|
instance
  OrdNat : Ord ℕ
  Ord.lt OrdNat = Agda.Builtin.Nat._<_

  OrdNat′ : Ord ℕ
  OrdNat′ = record { lt = Agda.Builtin.Nat._<_ }
|}
        );
      rejects
        (ord ^ "bad : Ord Bool\nbad = record { lt = λ _ _ → true }\n")
        "No instance of type Eq Bool";
      rejects
        (ord ^ "bad : Ord Bool\nOrd.lt bad = λ _ _ → true\n")
        "No instance of type Eq Bool");
  it "should search for an instance that unification already solved" (fun () ->
      let solved instances =
        {|
record C (n : ℕ) : Set where
  field val : ℕ

postulate
  c0 c1 : C 0
  foo : {{c : C 0}} → c ≡ c0 → ℕ
|}
        ^ instances ^ "\nbar : ℕ\nbar = foo refl\n"
      in
      rejects (solved "") "No instance of type C 0";
      accepts (solved "instance\n  i0 : C 0\n  i0 = c0\n");
      rejects (solved "instance\n  i1 : C 0\n  i1 = c1\n") "c0 != c1");
  it "should compare an irrelevant instance with the witness that solved it"
    (fun () ->
      let irrelevant ?(sort = "Set") instances use =
        Printf.sprintf
          {|
record Box (A : %s) .(x : A) : Set where
  constructor box

postulate
  C : ℕ → %s
  c1 : C 0
%s
foo : .{{c : C 0}} → Box (C 0) c → ℕ
foo _ = 0

pure : .{{c : C 0}} → Box (C 0) c
pure = box
%s|}
          sort sort instances use
      in
      let one = "  instance i : C 0\n" in
      rejects
        (irrelevant one "bar : Box (C 0) c1 → ℕ\nbar b = foo b\n")
        "c1 != i";
      accepts (irrelevant one "bar : Box (C 0) i → ℕ\nbar b = foo b\n");
      rejects
        (irrelevant "  instance i1 i2 : C 0\n"
           "bar : Box (C 0) i2 → ℕ\nbar b = foo b\n")
        "i2 != i1";
      rejects (irrelevant one "bar : Box (C 0) c1\nbar = pure\n") "c1 != i";
      (* A rewrite still finds an expression whose irrelevant instance has
         other evidence, as conversion ignores it. *)
      accepts
        {|
record NonZero (n : ℕ) : Set where

instance
  nz : {n : ℕ} → NonZero (suc n)
  nz = record {}

postulate
  _/_ : (m n : ℕ) .{{_ : NonZero n}} → ℕ
  lemma : ∀ m n .{{_ : NonZero n}} → (m * n) / n ≡ m

f : ∀ {m n} .{{x : NonZero n}} → (P : ℕ → Set) → P ((m * n) / n) → P m
f {m} {n} {{x}} P p rewrite lemma m n {{x}} = p
|};
      (* Proofs of a proposition are equal, whichever solved the goal. *)
      accepts ~options:"{-# OPTIONS --prop #-}\n"
        (irrelevant ~sort:"Prop" one "bar : Box (C 0) c1 → ℕ\nbar b = foo b\n"));
  let ready =
    {|
record Ready (n : ℕ) : Set where

instance
  ready : {n : ℕ} → Ready (suc n)
  ready = record {}

P : (n : ℕ) → .{{Ready n}} → Set
P n = ℕ

variable m : ℕ
|}
  in
  it "should search for erased instances in a generalized signature" (fun () ->
      (* Each module is checked or rejected as pinned Agda 2.8.0 does. *)
      accepts (ready ^ "g : P 1 → m ≡ m → ℕ\ng _ _ = 0\n");
      accepts (ready ^ "g : {{r : Ready m}} → P m → ℕ\ng _ = 0\n");
      accepts
        (ready
       ^ "module M (k : ℕ) {{r : Ready k}} where\n\
         \  g : P k → m ≡ m → ℕ\n\
         \  g _ _ = 0\n");
      accepts
        (ready
       ^ {|
h : ℕ → ℕ
h k = k
  where
    instance
      local : Ready 7
      local = record {}
    g : P 7 → m ≡ m → ℕ
    g _ _ = 0
|}
        );
      rejects (ready ^ "g : P 0 → m ≡ m → ℕ\ng _ _ = 0\n") "No instance of type";
      (* A postulate is a class too; Agda finds no instance of it. *)
      rejects
        (ready
       ^ {|
postulate C : ℕ → Set
Q : (n : ℕ) → .{{C n}} → Set
Q n = ℕ
g : Q 1 → m ≡ m → ℕ
g _ _ = 0
|}
        )
        "No instance of type C 1");
  it "should search classes that are variables, constructors, and fields"
    (fun () ->
      accepts
        {|
id′ : {A : Set} → {{A}} → A
id′ {{a}} = a

use : {A : Set} → {{a : A}} → A
use = id′
|};
      (* A local instance whose type has no class is no candidate. *)
      accepts (ready ^ "f : {{A : Set}} → {{r : Ready 3}} → P 3 → ℕ\nf _ = 0\n");
      let constructor =
        {|
data D : Set where
  instance c : D

get : {{D}} → D
get {{d}} = d

t : get ≡ c
t = refl
|}
      in
      accepts constructor;
      accepts ~options:"{-# OPTIONS --no-qualified-instances #-}\n" constructor;
      accepts
        (ready
       ^ {|
record Pack : Set where
  field
    {{inner}} : Ready 1
open Pack

use : Pack → ℕ
use p = f
  where
    f : {{Ready 1}} → ℕ
    f = 0
|}
        ));
  it "should define instances by the projections of an opened class" (fun () ->
      accepts
        {|
record Monoid (A : Set) : Set where
  field
    mempty : A
    _<>_ : A → A → A
open Monoid {{...}}

instance
  ListMonoid : {A : Set} → Monoid (List A)
  mempty {{ListMonoid}} = []
  _<>_ {{ListMonoid}} xs ys = xs

  NatMonoid : Monoid ℕ
  NatMonoid .mempty = 0
  NatMonoid ._<>_ = _+_

mconcat : {A : Set} → {{Monoid A}} → List A → A
mconcat [] = mempty
mconcat (x ∷ xs) = x <> mconcat xs

six : mconcat (1 ∷ 2 ∷ 3 ∷ []) ≡ 6
six = refl
|});
  it "should read the class of a goal as Agda's getOutputTypeName does"
    (fun () ->
      (* A sort is no class: InvalidInstanceHeadType. *)
      rejects
        (classes ^ "bad : Set\nbad = it\n")
        "instance search needs a goal whose type is a datatype";
      (* A variable is a class whose candidates are local. *)
      accepts (classes ^ "h : {B : Set} {{b : B}} → B\nh = it\n");
      (* A function stuck on a variable is a class. *)
      let stuck =
        classes
        ^ {|
data ⊤ : Set where tt : ⊤
T : Bool → Set
T true = ⊤
T false = ⊥
|}
      in
      accepts (stuck ^ "f : (b : Bool) → {{T b}} → T b\nf b = it\n");
      rejects
        (stuck ^ "g : (b : Bool) → T b\ng b = it\n")
        "No instance of type T b");
  it "should register an anonymous top-level instance without a signature"
    (fun () ->
      (* Pinned Agda 2.8.0 checks this module. *)
      accepts
        {|
record W : Set where
  field n : ℕ

w0 : W
w0 = record { n = 4 }

instance
  _ = w0

get : {{W}} → ℕ
get {{w}} = W.n w

t : get ≡ 4
t = refl
|});
  it "should search for erased goals after generalization" (fun () ->
      let ready =
        {|
record Ready (n : ℕ) : Set where

instance
  ready : {n : ℕ} → Ready (suc n)
  ready = record {}

P : (n : ℕ) → .{{Ready n}} → Set
P n = ℕ

variable m n : ℕ
|}
      in
      (* The search must not instantiate the generalizable variable. *)
      rejects
        (ready ^ "g : P m → ℕ\ng _ = 0\n")
        "No instance of type Ready m was found";
      accepts (ready ^ "g : P (suc m) → ℕ\ng _ = 0\n");
      (* A local candidate over another bound variable does not fit. *)
      accepts
        (ready
       ^ "h : .{{_ : Ready m}} .{{_ : Ready n}} → P m → P n → ℕ\nh _ _ = 0\n");
      (* A parameterized local instance is instantiated with metavariables. *)
      accepts
        {|
record Fresh (n : ℕ) : Set where

Q : (n : ℕ) → .{{Fresh n}} → Set
Q n = ℕ

h : ℕ → ℕ
h k = go 0
  where
    instance
      local : {j : ℕ} → Fresh (suc j)
      local = record {}
    go : Q 7 → ℕ
    go _ = k
|});
  it "should warn about instances that search can never use" (fun () ->
      (* The warnings pinned Agda reports for the same declarations. *)
      let warnings body =
        match
          Check.run ~path:"M.agda"
            (Source.of_string ("module M where\n" ^ body))
        with
        | Ok checked ->
            List.map
              (fun (diagnostic : Check.diagnostic) ->
                List.hd (String.split_on_char ' ' diagnostic.message))
              (Check.warnings checked)
        | Error diagnostic -> [ diagnostic.message ]
      in
      Test.assert_eq
        ~expected:[ "[InstanceWithExplicitArg]" ]
        (warnings "instance\n  f : {A : Set} → A → A\n  f x = x\n");
      Test.assert_eq
        ~expected:[ "[WrongInstanceDeclaration]" ]
        (warnings "instance\n  s : Set₁\n  s = Set\n"));
  it
    "should use constructors of parameterized datatypes and incoherent \
     candidates" (fun () ->
      accepts
        (classes
       ^ {|
data Is (b : Bool) : Bool → Set where
  instance same : Is b b

x : Is true true
x = it

postulate
  C : ∀ {a} → Set a → Set
  instance
    anyC : ∀ {a} {A : Set a} → C A
    anyD : ∀ {a} {A : Set a} → C A
{-# INCOHERENT anyC anyD #-}

y : C (ℕ → ℕ)
y = it

z : C Set
z = it

-- Agda ignores an overlap pragma for a function that is no instance.
not : Bool → Bool
not true = false
not false = true
{-# OVERLAPPABLE not #-}
|}
        ));
  it "should refuse a local instance that has no class" (fun () ->
      rejects
        (classes ^ "f : ℕ → ℕ\nf n = n\n  where instance _ = λ (m : ℕ) → m\n")
        "a local instance without a direct datatype result");
  it "should use an anonymous instance only in its own module" (fun () ->
      let anonymous =
        "postulate\n  A : Set\n  f : {{A}} → A\npostulate instance _ : A\n"
      in
      accepts (anonymous ^ "test : A\ntest = f\n");
      accepts ~options:"{-# OPTIONS --no-qualified-instances #-}\n"
        (anonymous ^ "test : A\ntest = f\n");
      rejects
        ~modules:[ ("Anonymous", "module Anonymous where\n" ^ anonymous) ]
        "open import Anonymous\ntest : A\ntest = f\n" "No instance of type A");
  it "should use record instance constructors and literal classes" (fun () ->
      (* Agda.Builtin.Unit declares [instance constructor tt]. *)
      accepts
        (classes
       ^ {|
open import Agda.Builtin.Unit

unit : ⊤
unit = it

record Empty : Set where
  instance constructor empty

e : Empty
e = it
|}
        );
      (* The literal classes are Agda's, so their functions are fields. *)
      accepts
        {|
open import Agda.Builtin.FromString
open import Agda.Builtin.String
open import Agda.Builtin.Unit

instance
  iIsString : IsString String
  iIsString .IsString.Constraint _ = ⊤
  iIsString .fromString s = s

hello : String
hello = "hello"
|});
  it
    "should preserve instance methods and their overlap pragmas when applying \
     a record module" (fun () ->
      let source body =
        {|postulate Flag : Set
data Same (x : Flag) : Flag → Set where
  same : Same x x
read : {{f : Flag}} → Flag
read {{f}} = f
record Box : Set where
  field value : Flag
|}
        ^ body
        ^ {|module Test (b : Box) where
  open Box b using (found)
  result : Same read (Box.value b)
  result = same
|}
      in
      let method_ = {|  instance
    found : Flag
    found = value
|} in
      let prefer = {|  prefer : {{f : Flag}} → Same read f
  prefer = same
|} in
      let fallback = method_ ^ "    {-# INCOHERENT found #-}\n" in
      let field = "  field other : Flag\n" in
      accepts ~bare:true (source fallback ^ prefer);
      accepts ~bare:true (source (method_ ^ field));
      rejects ~bare:true (source (fallback ^ field)) "before the last field";
      rejects ~bare:true (source method_ ^ prefer) "Resolve instance argument";
      rejects ~bare:true
        (source "  found : Flag\n  found = value\n")
        "No instance of type Flag");
  it "should declare the projection of an instance field keyword an instance"
    (fun () ->
      let record =
        {|
postulate
  P : Set

record Q : Set where
  constructor mkQ
  field instance p : P
|}
      in
      (* The constructor takes the field explicitly, and a local [Q] is no
         candidate for [P], as in pinned Agda. *)
      accepts
        (record
       ^ "open Q {{...}}\n\nuse : {{Q}} → P\nuse = p\n\nmk : P → Q\nmk = mkQ\n"
        );
      rejects
        (record
       ^ "it : {A : Set} → {{A}} → A\n\
          it {{x}} = x\n\n\
          use : {{Q}} → P\n\
          use = it\n")
        "No instance of type P";
      (* Applying the record module makes the copy of [p] an instance. *)
      accepts
        (record
       ^ "it : {A : Set} → {{A}} → A\n\
          it {{x}} = x\n\n\
          f : Q → P\n\
          f q = it\n\
         \  where open Q q\n");
      rejects "record R : Set₁ where\n  field instance {A} : Set\n"
        "expected an explicit or instance field signature");
  it "should retain instance visibility on a registered field projection"
    (fun () ->
      let source =
        {|
data P : Set where
  ok : P
record R : Set where
  constructor make
  field instance {{p}} : P
get : {{x : P}} → P
get {{x}} = x
|}
      in
      let use = "use : R → P\nuse x = get where open R x\n" in
      let build = "r : R\nr = make\n" in
      let candidate = "instance\n  good : P\n  good = ok\n" in
      accepts ~bare:true (source ^ use);
      accepts ~bare:true (source ^ candidate ^ build);
      rejects ~bare:true (source ^ build) "No instance of type P";
      rejects ~bare:true (source ^ candidate ^ use) "Resolve instance argument");
  it "should search families blocked on a bound or generalized projection"
    (fun () ->
      let family =
        {|
data Bool : Set where
  yes no : Bool
T : Bool → Set
T yes = Bool
T no = Bool → Bool
record Variant : Set where
  no-eta-equality
  field allowed : Bool
read : (v : Variant) → {{p : T (Variant.allowed v)}} → T (Variant.allowed v)
read v {{p}} = p
variable
  v w : Variant
data Eq {A : Set} (x : A) : A → Set where
  refl : Eq x x
|}
      in
      accepts ~bare:true
        (family
       ^ {|
opaque
  use : {{p : T (Variant.allowed v)}} → Eq (read v) p
  use = refl
|}
        );
      rejects ~bare:true
        (family
       ^ {|
opaque
  use : {{p : T (Variant.allowed w)}} → Eq (read v) (read v)
  use = refl
|}
        )
        "No instance of type T";
      rejects ~bare:true
        (family
       ^ {|
use : {{p q : T (Variant.allowed v)}} → Eq (read v) (read v)
use = refl
|}
        )
        "Resolve instance argument";
      let local =
        family
        ^ {|
get : (v : Variant) → T (Variant.allowed v) → T (Variant.allowed v)
get v p = read v
  where instance
    ok : T (Variant.allowed v)
    ok = p
|}
      in
      accepts ~bare:true local;
      rejects ~bare:true
        (local
       ^ {|
outside : (v : Variant) → T (Variant.allowed v)
outside v = read v
|}
        )
        "No instance of type T");
  it "should search for a waiting instance once generalized variables are bound"
    (fun () ->
      let group =
        {|
record IsGroup (G : Set) : Set where
  field _∙_ : G → G → G
open IsGroup {{...}}

record Group : Set₁ where
  field
    G : Set
    {{IsG}} : IsGroup G
open Group using () renaming (G to [_])

variable
  G : Group

postulate
  idem : (x : [ G ]) → (x ∙ x) ≡ x

ℕ-group : Group
ℕ-group = record { G = ℕ ; IsG = record { _∙_ = λ m n → m } }
|}
      in
      (* The instance is the field of the bound [G], as Agda's Issue3358
         finds it, so it computes once [G] is given. *)
      accepts (group ^ "use : (n : ℕ) → n ≡ n\nuse n = idem {G = ℕ-group} n\n");
      rejects
        (group ^ "use : (n : ℕ) → n ≡ n\nuse n = idem {G = ℕ-group} (suc n)\n")
        "!=<";
      (* No candidate serves a bound variable's class. *)
      rejects
        {|
record Eq (A : Set) : Set where
  field _==_ : A → A → Bool
open Eq {{...}}

variable
  A : Set

same : (x : A) → (x == x) ≡ true → Bool
same x _ = true
|}
        "No instance of type Eq A was found");
  let defaults =
    {|
record Default (A : Set) : Set where
  field value : A

get : {A : Set} → {{d : Default A}} → A
get {{d}} = Default.value d
|}
  in
  it "should use a generalized instance only after binding its signature"
    (fun () ->
      rejects
        (defaults
       ^ {|
variable
  A : Set
  {{d}} : Default A
agrees : Default.value d ≡ get
agrees = refl
|}
        )
        "No instance of type Default";
      rejects
        (defaults
       ^ {|
variable
  A : Set
  .{{d}} : Default A
postulate observe : {A : Set} → .(Default A) → A
postulate law : observe d ≡ get
|}
        )
        "No instance of type Default";
      accepts
        (defaults
       ^ {|
variable {{d}} : Default ℕ
inside : Default.value d ≡ Default.value d → ℕ
inside {{d}} _ = get
law : inside {{record { value = 4 }}} refl ≡ 4
law = refl
|}
        ));
  let package =
    defaults
    ^ {|
record Package : Set₁ where
  field
    A : Set
    {{d}} : Default A
|}
  in
  it "should reach a nested generalized instance only through eta records"
    (fun () ->
      let nested option =
        package ^ "record Outer : Set₁ where\n" ^ option
        ^ {|  field inner : Package

variable o : Outer
nestedLaw : Default.value (Package.d (Outer.inner o)) ≡ get
nestedLaw = refl
|}
      in
      accepts (nested "");
      rejects (nested "  no-eta-equality\n") "No instance of type Default");
  it "should search a generalized instance field under module parameters"
    (fun () ->
      let source =
        package
        ^ {|

module M (k : ℕ) where
  variable p : Package
  agrees : Default.value (Package.d p) ≡ get
  agrees = refl

law : (k : ℕ) → k ≡ k
law k = M.agrees k {record { A = ℕ ; d = record { value = k } }}
|}
      in
      accepts source;
      rejects
        (source ^ "outside : ℕ\noutside = get\n")
        "No instance of type Default");
  let class_ =
    "record C (A : Set) : Set where\n  field c : A\nopen C {{...}}\n"
  in
  let parameterized =
    class_
    ^ {|
module M (n : ℕ) where
  instance
    cn : C ℕ
    cn = record { c = n }
  inside : c ≡ n
  inside = refl
|}
  in
  it "should apply an instance to the parameters of its module" (fun () ->
      (* Outside its module the instance takes the parameter explicitly, so
         it is no candidate, as in pinned Agda. *)
      rejects (parameterized ^ "x : ℕ\nx = c\n") "No instance of type C Nat";
      (* A hidden parameter is solved by the comparison, or left unsolved. *)
      accepts
        (class_
       ^ {|
module _ {A : Set} {{_ : C A}} where
  instance
    cf : C (ℕ → A)
    cf = record { c = λ _ → c }
  postulate instance _ : C Bool
  b : Bool
  b = c

instance
  c0 : C ℕ
  c0 = record { c = 0 }

f : (ℕ → ℕ)
f = c

x : f 3 ≡ 0
x = refl
|}
        );
      rejects
        (class_
       ^ "module _ {n : ℕ} where\n  postulate instance cn : C ℕ\nx : ℕ\nx = c\n"
        )
        "unsolved metavariable";
      accepts ~options:"{-# OPTIONS --no-qualified-instances #-}\n"
        (class_
       ^ "module M (n : ℕ) where\n\
         \  instance\n\
         \    cn : C ℕ\n\
         \    cn = record { c = n }\n\
         \  inside : c ≡ n\n\
         \  inside = refl\n"));
  it "should make the copies of instances by module application instances"
    (fun () ->
      accepts (parameterized ^ "module N = M 3\nx : c ≡ 3\nx = refl\n");
      accepts (parameterized ^ "open M 4\nx : c ≡ 4\nx = refl\n");
      rejects (parameterized ^ "module N = M 3\nx : c ≡ 4\nx = refl\n") "!=<";
      rejects
        (parameterized ^ "module N = M 3\nopen M 4\nx : ℕ\nx = c\n")
        "candidates cn, cn";
      (* Given one of two arguments the copy still takes the other
         explicitly, so it is no candidate either. *)
      rejects
        (class_
       ^ "module M (n m : ℕ) where\n\
         \  instance\n\
         \    cn : C ℕ\n\
         \    cn = record { c = n + m }\n\
          module N = M 3\n\
          x : ℕ\n\
          x = c\n")
        "No instance of type C Nat";
      accepts
        ~modules:
          [
            ( "Parameterized",
              "module Parameterized where\n" ^ prelude ^ parameterized );
          ]
        "open import Parameterized\n\
         open M 5\n\
         open C {{...}}\n\
         x : c ≡ 5\n\
         x = refl\n");
  it "should use the instances of a named where module within its clause"
    (fun () ->
      let where_ =
        class_
        ^ "f : ℕ → ℕ\n\
           f n = c\n\
          \  module W where\n\
          \    instance\n\
          \      x : C ℕ\n\
          \      x = record { c = n }\n\
           g : f 4 ≡ 4\n\
           g = refl\n"
      in
      accepts where_;
      (* Outside its clause the module is not in scope, nor its instance. *)
      rejects (where_ ^ "h : ℕ\nh = c\n") "No instance of type C Nat";
      accepts
        (class_
       ^ "f : ℕ → ℕ\n\
          f n = c\n\
         \  module W where\n\
         \    postulate instance x : C ℕ\n"));
  it "should not search the domain of a non-dependent instance arrow" (fun () ->
      let class_ =
        "postulate\n  C : Set → Set\n  m : {A : Set} {{_ : C A}} → A → Set\n"
      in
      (* Agda checks [{{C A}} → B] without its domain in the context. *)
      rejects
        (class_ ^ "postulate\n  q : {A : Set} → {{C A}} → (x : A) → m x\n")
        "No instance of type C A";
      accepts
        (class_ ^ "postulate\n  q : {A : Set} → {{_ : C A}} → (x : A) → m x\n");
      accepts (class_ ^ "q : {A : Set} → {{C A}} → A → Set\nq x = m x\n"));
  it "should search a goal with a generalizable variable once it is bound"
    (fun () ->
      let eq =
        {|
record Eq (A : Set) : Set where
  field _≈_ : A → A → Bool
open Eq {{...}}

instance
  eqNat : Eq ℕ
  eqNat = record { _≈_ = λ _ _ → true }

record Setoid : Set₁ where
  field
    Carrier : Set
    {{eq}} : Eq Carrier
open Setoid

variable
  A : Set
  x : A
  S : Setoid
  y : Carrier S
|}
      in
      (* No candidate may solve the variable [x.A]. *)
      rejects
        (eq ^ "postulate\n  q : (x ≈ x) ≡ true\n")
        "No instance of type Eq";
      (* The instance field of the bound [S] serves [Eq (Carrier S)]. *)
      accepts (eq ^ "q : (y ≈ y) ≡ (y ≈ y)\nq = refl\n"));
  it "should keep generalized variables rigid in nested instance searches"
    (fun () ->
      let prefix =
        {|
record C (A : Set) : Set where
  field pick : A
instance
  n : C ℕ
  n = record { pick = zero }
  cs : {A : Set} {{_ : C A}} → C (List A)
  cs = record { pick = [] }
record P (A : Set) {{p : C A}} : Set where
  field holds : A
variable
  A B : Set
postulate
  q : |}
      in
      let nested = prefix ^ "{{c : C A}} → P (List (List A))\n" in
      accepts nested;
      accepts ~options:"{-# OPTIONS --backtracking-instance-search #-}\n" nested;
      rejects (prefix ^ "P (List A)\n") "No instance of type C A";
      rejects (prefix ^ "{{c : C B}} → P (List A)\n") "No instance of type C A";
      rejects
        (prefix ^ "{{c d : C A}} → P (List A)\n")
        "Failed to solve the following constraints");
  it "should wait with backtracking for a class argument not yet known"
    (fun () ->
      accepts ~options:"{-# OPTIONS --backtracking-instance-search #-}\n"
        {|
record C (A : Set) : Set where
  field c : A → ℕ
open C {{...}}

instance
  cList : {A : Set} {{_ : C A}} → C (List A)
  cList = record { c = λ _ → 1 }

record S : Set₁ where
  field
    Carrier : Set
    {{eqC}} : C Carrier
open S

variable
  s : S

postulate
  q : (z : Carrier s) → c z ≡ c z

record Ix (n : ℕ) : Set where
  field ix : ℕ
open Ix {{...}}

instance
  ixSuc : {n : ℕ} → Ix (suc n)
  ixSuc = record { ix = 1 }

r : (n : ℕ) → ℕ
r n = ix {n = suc n}

t : {X : Set} {{_ : C X}} → X → ℕ
t x = c x
|});
  it "should infer a constructor field through a nested instance" (fun () ->
      let options = "{-# OPTIONS --backtracking-instance-search #-}\n" in
      let source goal =
        {|
data Tree : Set where
  leaf : Tree
  fork : Tree → Tree → Tree
data Sub : Tree → Tree → Set where
  same : ∀ {t} → Sub t t
  left : ∀ {s l r} → Sub s l → Sub s (fork l r)
  right : ∀ {s l r} → Sub s r → Sub s (fork l r)

instance
  here : ∀ {t} → Sub t t
  here = same
  downL : ∀ {s l r} → {{_ : Sub s l}} → Sub s (fork l r)
  downL {{p}} = left p
  downR : ∀ {s l r} → {{_ : Sub s r}} → Sub s (fork l r)
  downR {{p}} = right p

postulate
  A : Set
  f : ∀ {s t} → {{_ : Sub s t}} → A
test : Tree → A
test x = f |}
        ^ goal ^ "\n"
      in
      let accepts_goal goal = accepts ~bare:true ~options (source goal) in
      let rejects_goal goal = rejects ~bare:true ~options (source goal) in
      accepts_goal "{fork x _} {fork (fork x leaf) leaf}";
      accepts_goal "{fork x _} {fork leaf (fork x leaf)}";
      rejects_goal "{fork x _} {fork (fork x leaf) (fork x (fork leaf leaf))}"
        "Resolve instance argument";
      rejects_goal "{fork x _} {fork leaf leaf}" "No instance of type";
      rejects_goal "{fork _ x} {fork (fork x leaf) leaf}" "No instance of type";
      accepts_goal "{fork x _} {fork x leaf}";
      rejects_goal "{fork x _} {fork (fork x leaf) (fork x leaf)}"
        "Resolve instance argument");
  it "should compare solutions as the candidates are applied" (fun () ->
      (* [i1 {_X}] unfolds to [i0]'s record, but [_X] is still open, so
         the goal [C _X] stays ambiguous, as in pinned Agda. *)
      let program body =
        classes
        ^ "record C (A : Set) : Set where\n\
          \  field c : A → ℕ\n\
           instance\n\
          \  i0 : C Bool\n\
          \  i0 = record { c = λ _ → 1 }\n\
          \  i1 : {X : Set} {{_ : C X}} → C ℕ\n\
          \  i1 = record { c = λ _ → " ^ body ^ " }\np0 : C ℕ\np0 = it\n"
      in
      rejects (program "1") "Failed to solve the following constraints";
      rejects (program "2") "Failed to solve the following constraints");
  it "should take every meaning of an ambiguous instance name" (fun () ->
      (* The [q] of [open Q qv] and that of [open Q qq] are both in scope,
         as is [i1]: pinned Agda lists all three as candidates. *)
      let program extra =
        "record C (A : Set) : Set where\n\
        \  field c : A → ℕ\n\
         open C {{...}}\n\
         record Q (A : Set) : Set where\n\
        \  field instance q : C A\n\
         qv : Q Bool\n\
         qv = record { q = record { c = λ _ → 4 } }\n\
         open Q qv\n" ^ extra
        ^ "p0 : Q Bool → ℕ\np0 qq = c true\n  where open Q qq\n"
      in
      rejects
        (program "instance\n  i1 : C Bool\n  i1 = record { c = λ _ → 2 }\n")
        "candidates q, i1, q qq";
      rejects (program "") "candidates q, q qq");
  it "should leave an irrelevant instance to irrelevant goals" (fun () ->
      let irrelevant =
        "it : {A : Set} {{_ : A}} → A\n\
         it {{x}} = x\n\
         postulate\n\
        \  A : Set\n\
        \  instance .a : A\n"
      in
      (* Agda's Issue551a. *)
      rejects (irrelevant ^ "x : A\nx = it\n") "No instance of type A";
      accepts
        (irrelevant ^ "postulate\n  f : .{{_ : A}} → Set\nx : Set\nx = f\n"));
  it "should try an instance of a stuck type for every class" (fun () ->
      (* Agda's Issue7486: [F d] is stuck on [d], so [i] is a candidate
         for [A] beside [a], and the goal stays ambiguous. *)
      let stuck instance_ =
        "it : {A : Set} {{_ : A}} → A\n\
         it {{x}} = x\n\
         postulate\n\
        \  A : Set\n\
         data D : Set where\n\
        \  con : D\n\
         F : D → Set\n\
         F con = A\n\
         postulate\n\
        \  instance a : A\n" ^ instance_ ^ "x : A\nx = it\n"
      in
      rejects
        (stuck "postulate\n  instance i : {d : D} → F d\n")
        "candidates a, i";
      accepts (stuck ""));
  it "should open a record module with unicode instance brackets" (fun () ->
      accepts
        "record Fun (A B : Set) : Set where\n\
        \  field applyTo : A → B\n\
         open Fun ⦃ … ⦄ public\n\
         instance\n\
        \  idℕ : Fun ℕ ℕ\n\
        \  idℕ = record { applyTo = λ n → n }\n\
         x : ℕ\n\
         x = applyTo 3\n");
  it "should declare the instances of a mutual block before their bodies"
    (fun () ->
      (* Agda's Issue2753 without sizes: [r] uses [r′] declared after it. *)
      let mutual_ signature =
        "mutual\n\
        \  data D : Set where\n\
        \    c : D′ → D\n\
        \    e : D\n\
        \  data D′ : Set where\n\
        \    box : D → D′\n\
         record Fun (A B : Set) : Set where\n\
        \  field applyTo : A → B\n\
         open Fun {{...}}\n\
         mutual\n" ^ signature
        ^ "  instance\n\
          \    r : Fun D D\n\
          \    Fun.applyTo r (c y) = c (applyTo y)\n\
          \    Fun.applyTo r e = e\n\
          \    r′ : Fun D′ D′\n\
          \    Fun.applyTo r′ (box x) = box (applyTo x)\n"
      in
      accepts (mutual_ "");
      rejects
        (mutual_ "  q : Fun D D\n  instance\n    q = r\n")
        "an instance with a signature outside its block");
  it "should take an overlap pragma inside an instance block" (fun () ->
      let block pragma =
        "it : {A : Set} {{_ : A}} → A\n\
         it {{x}} = x\n\
         postulate\n\
        \  C : Set → Set\n\
        \  c : {A : Set} → C A\n\
        \  d : C ℕ\n\
         instance\n\
        \  anyC : {A : Set} → C A\n\
        \  anyC = c\n" ^ pragma ^ "  natC : C ℕ\n  natC = d\nx : C ℕ\nx = it\n"
      in
      accepts (block "  {-# OVERLAPPABLE anyC #-}\n");
      rejects (block "") "Failed to solve the following constraints")
