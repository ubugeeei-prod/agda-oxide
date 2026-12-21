let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should wait for the second pattern's record before projecting fields"
    (fun () ->
      let source argument =
        {|
open import Agda.Builtin.Bool using (Bool; true)
record R : Set where
  no-eta-equality
  pattern
  constructor mk
  field b : Bool
postulate
  use : {A : Set} → (Bool → A → Bool) → A → Bool
  r : R
test : Bool
test = use (λ a (mk x) → x) |}
        ^ argument ^ "\n"
      in
      accepts ~bare:true (source "r");
      rejects ~bare:true (source "true") "a pattern binder needs";
      rejects ~bare:true (source "_") "a pattern binder needs");
  it "should check a record once a later argument selects the family branch"
    (fun () ->
      let source field index =
        {|
data K : Set where
  rel arr : K
record R : Set where
  field to : K
F : K → Set
F rel = R
F arr = K → K
data Tag (k : K) : Set where
  tag : Tag k
postulate
  run : {k : K} → F k → Tag k → K
test : K
test = run (record { to = |}
        ^ field ^ " }) (tag {" ^ index ^ "})\n"
      in
      accepts (source "rel" "rel");
      rejects (source "rel" "arr") "is not a record type";
      rejects (source "K" "rel") "Set !=< K");
  it "should check explicit instance arguments" (fun () ->
      accepts
        {|
it : {A : Set} → {{A}} → A
it {{x}} = x
a : it {{3}} ≡ 3
a = refl
named : {A : Set} {{x : A}} → A
named {{x = y}} = y
b : named {{x = 4}} ≡ 4
b = refl
|};
      rejects "it : {{ℕ}} → ℕ\nit {{x}} = x\nn : ℕ\nn = it\n"
        "No instance of type";
      rejects
        "it : {A : Set} → {{A}} → A\nit {{x}} = x\nn : ℕ\nn = it {{true}}\n"
        "!=<");
  it "should ensure that a field is projected after a dot" (fun () ->
      let records =
        {|
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open _×_
record Irr (A : Set) : Set where
  constructor [_]
  field .irr : A
open Irr
|}
      in
      accepts
        (records
       ^ {|
p : ℕ × (Bool × ℕ)
p = 1 , (true , 3)
a : p .fst ≡ 1
a = refl
b : p .snd .snd ≡ 3
b = refl
c : (p .snd) .fst ≡ snd p .fst
c = refl
make : {A : Set} → A → A × A
make x = x , x
d : make 2 .fst + make 3 .snd ≡ 5
d = refl
swap : ℕ × Bool → Bool × ℕ
swap q = q .snd , q .fst
|}
        );
      rejects (records ^ "p : ℕ\np = 1 .fst\n") "fst is not a field of Nat";
      rejects
        (records ^ "f : ℕ → ℕ × ℕ\nf n = n , n\np : ℕ\np = f .fst\n")
        "fst is not a field of";
      (* An irrelevant field has no projection function, in any position. *)
      rejects
        (records ^ "bad : {A : Set} → Irr A → Irr A\nbad r = [ r .irr ]\n")
        "the projection of an irrelevant field cannot be used";
      rejects
        (records ^ "bad : {A : Set} → Irr A → Irr A\nbad r = [ irr r ]\n")
        "the projection of an irrelevant field cannot be used");
  it "should ensure that a variable given twice does not block what ignores it"
    (fun () ->
      let compose =
        {|
infixr 9 _∘_
infixr -1 _$_
_$_ : ∀ {A : Set} {B : A → Set} → ((x : A) → B x) → ((x : A) → B x)
f $ x = f x
_∘_ : ∀ {A : Set} {B : A → Set} {C : {x : A} → B x → Set} →
      (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) → ((x : A) → C (g x))
f ∘ g = λ x → f (g x)
|}
      in
      (* The family of [_$ a] is a metavariable applied to [a] twice: once as a
     variable in scope and once as the argument. It is constant, so it is
     found. *)
      accepts
        (compose
       ^ {|
t : {A B : Set} → A → (B → ⊥) → (A → B) → ⊥
t a ¬b = ¬b ∘ (_$ a)
u : {A B : Set} → A → (B → ⊥) → (A → B) → ⊥
u a ¬b = ¬b ∘ (λ f → f a)
pick : {P : ℕ → ℕ → Set} (n : ℕ) → P n n → P n n
pick n p = p
good : (n : ℕ) → 3 ≡ 3
good n = pick n refl
|}
        );
      (* Two equations that each repeat a variable can settle the matter between
     them: [?g x = f x] shows that [y] is of no use, and [?g y = f y] is then
     a pattern. *)
      accepts
        {|
cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl
icong : ∀ {A B : Set} {f : A → B} {x y} → x ≡ y → f x ≡ f y
icong = cong _
icong′ : ∀ {A B : Set} {f : A → B} {x y} → x ≡ y → f x ≡ f y
icong′ {f = f} {x} {y} p = cong _ p
|};
      (* One such equation alone does not. *)
      rejects
        {|
u : (f : ℕ → ℕ) (x : ℕ) → f x ≡ f x → ℕ
u f x q = x
v : (f : ℕ → ℕ) (x : ℕ) → ℕ
v f x = u _ x (refl {x = f x})
|}
        "unsolved metavariable";
      (* A family that must mention the repeated variable is not guessed. *)
      rejects
        {|
pick : {P : ℕ → ℕ → Set} (n : ℕ) → P n n → P n n
pick n p = p
bad : (n : ℕ) → n ≡ n
bad n = pick n refl
|}
        "unsolved metavariable");
  it "should ensure that a stuck application is compared by its arguments"
    (fun () ->
      let decisions =
        {|
open import Agda.Builtin.Unit using (⊤; tt)
T : Bool → Set
T true = ⊤
T false = ⊥
infix 2 _because_
record Dec (A : Set) : Set where
  constructor _because_
  field
    does : Bool
    proof : T does → A
isYes : {A : Set} → Dec A → Bool
isYes (true because _) = true
isYes (false because _) = false
True : {A : Set} → Dec A → Set
True a? = T (isYes a?)
toWitness : {A : Set} {a? : Dec A} → True a? → A
toWitness {a? = true because p} _ = p tt
toWitness {a? = false because _} ()
|}
      in
      (* [True ?a] against [True d]: every clause of [T] and of [isYes] gives a
     constructor or a type, so [T (isYes ?a)] can only be the stuck
     [T (isYes d)] by [?a] being [d]. *)
      accepts
        (decisions
       ^ {|
use : {A : Set} (d : Dec A) → True d → A
use d s = toWitness s
apply : {A : Set} (d : ℕ → Dec A) → True (d 0) → A
apply d s = toWitness s
|}
        );
      (* A function that may reduce to itself gives no such conclusion:
     [skip (suc m)] is [skip m] as well. *)
      rejects
        {|
skip : ℕ → ℕ
skip zero = zero
skip (suc n) = skip n
P : ℕ → Set
P n = n ≡ n
use : {n : ℕ} → P (skip n) → ℕ
use {n} _ = n
t : (m : ℕ) → P (skip m) → ℕ
t m p = use p
|}
        "unsolved");
  it "should ensure that idiom brackets apply through pure and ap" (fun () ->
      let maybe =
        {|
data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A
pure : {A : Set} → A → Maybe A
pure = just
infixl 4 _<*>_
_<*>_ : {A B : Set} → Maybe (A → B) → Maybe A → Maybe B
just f <*> just x = just (f x)
_ <*> _ = nothing
|}
      in
      accepts
        (maybe
       ^ {|
a : ⦇ suc (just 2) ⦈ ≡ just 3
a = refl
b : ⦇ just 1 + just 2 ⦈ ≡ just 3
b = refl
c : ⦇ 5 ⦈ ≡ just 5
c = refl
d : ⦇ (just 1) + nothing ⦈ ≡ nothing
d = refl
e : Maybe ℕ
e = ⦇ _+_ (just 1) (just 2) ⦈
|}
        );
      (* The brackets mean whatever [pure] and [_<*>_] are where they stand. *)
      accepts
        {|
pure : ℕ → ℕ
pure n = suc n
_<*>_ : ℕ → ℕ → ℕ
m <*> n = m + n
a : ⦇ 1 2 3 ⦈ ≡ 7
a = refl
|};
      rejects "t : ℕ\nt = ⦇ suc 2 ⦈\n" "pure needs to be in scope");
  it "should ensure that record expressions need a record type" (fun () ->
      let r = "record R : Set where\n  field\n    n : ℕ\n    b : Bool\n" in
      accepts (r ^ "x : R\nx = record { n = 1 ; b = true }\n");
      accepts (r ^ "x : R\nx = record { b = true ; n = 1 }\n");
      (* A field that is left out is to be inferred, like an underscore. *)
      rejects (r ^ "x : R\nx = record { n = 1 }\n") "unsolved metavariable";
      accepts
        {|
open import Agda.Builtin.Unit using (⊤)
record Setoid : Set₁ where
  field
    Carrier : Set
    _≈_ : Carrier → Carrier → Set
    extra : ⊤
s : Setoid
s = record { _≈_ = _≡_ {A = ℕ} }
a : Setoid.Carrier s ≡ ℕ
a = refl
record Dep : Set where
  field
    n : ℕ
    p : n ≡ 3
d : Dep
d = record { p = refl }
b : Dep.n d ≡ 3
b = refl
|};
      (* An assignment to a field that the record does not have is scope
         checked, ignored, and reported with TooManyFields. *)
      accepts (r ^ "x : R\nx = record { n = 1 ; b = true ; c = Set }\n");
      rejects ~options:"{-# OPTIONS -W ignore -WTooManyFields -Werror #-}\n"
        (r ^ "x : R\nx = record { n = 1 ; b = true ; c = 0 }\n")
        "[TooManyFields] The record type R does not have the field c";
      rejects ~options:"{-# OPTIONS -W ignore -WTooManyFields -Werror #-}\n"
        (r ^ "x : R → R\nx y = record y { c = 0 ; d = 0 }\n")
        "[TooManyFields] The record type R does not have the fields c, d but \
         it would have the fields n, b";
      rejects
        (r ^ "x : R\nx = record { n = 1 ; b = true ; c = λ y → z }\n")
        "not in scope: z";
      rejects (r ^ "x : R\nx = record { n = true ; b = true }\n") "!=<";
      rejects "x : ℕ\nx = record { n = 1 }\n" "is not a record type");

  it "should infer and check updates without changing record parameters"
    (fun () ->
      accepts
        {|
record Pair (A : Set) : Set where
  field first second : A

make : ℕ → Pair ℕ
make n = record { first = n ; second = 7 }

edit : Pair ℕ → Pair ℕ
edit old = record (record old {}) { first = Pair.second old }

from-expected : Pair ℕ
from-expected = record (record { first = 1 ; second = 2 }) { second = 3 }

inferred = record (make 3) { first = 5 }

changed : Pair.first inferred ≡ 5
changed = refl

retained : Pair.second inferred ≡ 7
retained = refl

outer-scope : Pair.first (edit (make 4)) ≡ 7
outer-scope = refl

base-literal : Pair.first from-expected ≡ 1
base-literal = refl
|};
      (* An update whose expected type is still a metavariable infers its
         record from the base, as pinned Agda 2.8.0 does. *)
      let through_meta claim =
        {|
record Pair (A : Set) : Set where
  field first second : A

make : ℕ → Pair ℕ
make n = record { first = n ; second = 7 }

id : {A : Set} → A → A
id a = a

claim : |}
        ^ claim ^ "\nclaim = refl\n"
      in
      accepts
        (through_meta "Pair.second (id (record (make 3) { second = 9 })) ≡ 9");
      rejects
        (through_meta "Pair.first (id (record (make 3) { second = 9 })) ≡ 9")
        "!=");
  it "should recheck inherited fields and infer new hidden fields" (fun () ->
      let sized =
        {|
data Size : ℕ → Set where
  here : (n : ℕ) → Size n

record Sized : Set where
  field
    {length} : ℕ
    size : Size length

original : Sized
original = record { size = here 2 }
|}
      in
      accepts
        (sized
       ^ {|
short : Sized
short = record original { size = here 1 }

updated-index : Sized.length short ≡ 1
updated-index = refl
|}
        );
      rejects
        (sized ^ "bad : Sized\nbad = record original { length = 1 }\n")
        "!=<");
  it "should infer a fresh instance for an omitted instance field" (fun () ->
      let box =
        {|
record Box : Set where
  constructor box
  field
    ⦃ hidden ⦄ : ℕ
    value : ℕ

old : Box
old = box ⦃ 2 ⦄ 3
|}
      in
      accepts
        (box
       ^ {|
instance
  chosen : ℕ
  chosen = 1

edit : Box
edit = record old { value = 4 }

inferred-instance : Box.hidden edit ≡ 1
inferred-instance = refl
|}
        );
      rejects
        (box ^ "bad : Box\nbad = record old { value = 4 }\n")
        "No instance of type");
  it "should check omitted irrelevant fields in an update" (fun () ->
      let box field =
        "data Empty : Set where\nrecord Box : Set where\n  field\n    " ^ field
        ^ " : Empty\n    value : ℕ\n"
      in
      let edit fields = "edit : Box → Box\nedit old = record old " ^ fields in
      rejects
        (box ".erased" ^ edit "{ value = 4 }\n")
        "projection of an irrelevant field";
      rejects (box ".{erased}" ^ edit "{ value = 4 }\n") "unsolved metavariable");
  it "should wait for a later argument to determine the record to update"
    (fun () ->
      let header =
        {|
record R : Set where
  field n m : ℕ
apply : {A : Set} → (A → A) → A → A
apply f x = f x
pair : R
pair = record { n = 0 ; m = 2 }
|}
      in
      accepts
        (header
       ^ {|
record S : Set where
  field n : Bool
test = apply (λ r → record r { n = 1 }) pair
updated : R.n test ≡ 1
updated = refl
inherited : R.m test ≡ 2
inherited = refl
|}
        );
      rejects
        (header ^ "bad = apply (λ r → record r { n = true }) pair\n")
        "!=<";
      rejects
        (header ^ "bad = apply (λ r → record r { n = 1 }) 0\n")
        "is not a record type";
      rejects
        (header ^ "bad = λ r → record r { n = 1 }\n")
        "unsolved constraint");
  it "should check termination through the base of a record update" (fun () ->
      let box = "record Box : Set where\n  field first second : ℕ\n" in
      accepts
        (box
       ^ {|
loop : ℕ → Box
loop zero = record { first = 1 ; second = 2 }
loop (suc n) = record (loop n) { first = n }

computes : Box.second (loop 2) ≡ 2
computes = refl
|}
        );
      rejects
        (box ^ "loop : Box\nloop = record loop {}\n")
        "termination checking failed");
  it "should require a valid base and distinct unqualified field names"
    (fun () ->
      let box =
        {|
record Box (A : Set) : Set where
  field value : A

old : Box ℕ
old = record { value = 1 }
|}
      in
      rejects
        (box ^ "bad : Box Bool\nbad = record old { value = true }\n")
        "!=<";
      rejects (box ^ "bad : Box ℕ\nbad = record 0 { value = 2 }\n") "!=<";
      rejects (box ^ "bad = record 0 {}\n") "is not a record type";
      let fatal flag = "{-# OPTIONS -W ignore -W" ^ flag ^ " -Werror #-}\n" in
      rejects ~options:(fatal "TooManyFields")
        (box ^ "bad = record old { other = 2 }\n")
        "[TooManyFields] The record type Box does not have the field other";
      rejects ~options:(fatal "DuplicateFields")
        (box ^ "bad = record old { value = 2 ; value = 3 }\n")
        "[DuplicateFields] Duplicate field value in record";
      accepts
        (box
       ^ "bad = record old { value = 2 ; value = 3 ; other = 4 }\n\
          check : Box.value bad ≡ 2\n\
          check = refl\n"));

  it "should infer a qualified record and check its dependent fields" (fun () ->
      accepts
        {|
module Qualified where
  record Result (A : Set) : Set where
    field
      item : A
      proof : item ≡ item
module Alias = Qualified

outside : Qualified.Result ℕ
outside = nested
  where nested = record { item = 3 ; proof = refl }

computed : Alias.Result.item outside ≡ 3
computed = refl
|});
  it "should infer a record against an unknown argument type" (fun () ->
      accepts
        {|
record Item : Set where
  field value : ℕ

ignore : {A : Set} → A → ℕ
ignore _ = 3

computed : ignore (record { value = 4 }) ≡ 3
computed = refl
|});
  it "should keep the parameters captured by a record's enclosing module"
    (fun () ->
      accepts
        {|
module M (A : Set) (a : A) where
  record R : Set where
    field value : A
  chosen : R
  chosen = nested
    where nested = record { value = a }
  computes : R.value chosen ≡ a
  computes = refl
|});
  it "should reject an unresolved choice between qualified record types"
    (fun () ->
      rejects
        {|
module First where
  record R : Set where
    field item : ℕ
module Second where
  record R : Set where
    field item : ℕ

bad = record { item = 3 }
|}
        "ambiguous record expression");
  it "should wait for the type of a record expression its fields leave open"
    (fun () ->
      let records =
        {|
module First where
  record R : Set where
    field item extra : ℕ
module Second where
  record R : Set where
    field item : ℕ
open First
open Second

use : First.R → ℕ
use r = First.R.item r + First.R.extra r
pick : {A : Set} → A → A → A
pick x _ = x
postulate other : First.R
|}
      in
      accepts
        (records
       ^ {|
total : ℕ
total = use helper + use (pick (record { item = 5 ; extra = 6 }) other)
  where
    module M where
      extra = 2
    helper = record { item = 1 ; M }

proof : total ≡ 14
proof = refl
|}
        );
      rejects
        (records ^ "bad : ℕ\nbad = pick (record { item = 1 }) 2\n")
        "is not a record type";
      rejects
        (records
       ^ {|
ignore : {A : Set} → A → ℕ
ignore _ = 0
bad = ignore (record { item = 1 })
|}
        )
        "ambiguous record expression";
      rejects
        (records
       ^ {|
same : {A : Set} (x y : A) → x ≡ y → ℕ
same _ _ _ = 0
bad = same (record { item = 1 ; extra = 1 }) other refl
|}
        )
        "!=<");
  it "should solve a metavariable from projections of projections" (fun () ->
      accepts
        {|
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

record Cat : Set₁ where
  field
    Obj : Set
    Hom : Obj → Obj → Set

Prod : Cat → Cat → Cat
Prod C D = record
  { Obj = Σ (Cat.Obj C) (λ _ → Cat.Obj D)
  ; Hom = λ a b → Σ (Cat.Hom C (fst a) (fst b)) (λ _ → Cat.Hom D (snd a) (snd b))
  }

postulate
  F : Cat → Cat → Set
  assoc : (A B C : Cat) → F (Prod (Prod A B) C) (Prod A (Prod B C))
  C : Cat

assoc′ : F (Prod (Prod C C) C) (Prod C (Prod C C))
assoc′ = assoc _ _ _
|});
  it "should require a visible record type and still check assignments"
    (fun () ->
      let record = {|
record Item : Set where
  field item : ℕ
|} in
      let library =
        ( "Library",
          "module Library where\n\
           open import Agda.Builtin.Nat renaming (Nat to ℕ)\n" ^ record )
      in
      rejects ~modules:[ library ]
        "import Library using ()\nbad = record { item = 3 }\n"
        "no record in scope has the written fields";
      rejects
        (record ^ "bad = record { absent = 3 }\n")
        "no record in scope has the written fields";
      rejects (record ^ "bad = record { item = true }\n") "!=<";
      rejects ~options:"{-# OPTIONS -W ignore -WDuplicateFields -Werror #-}\n"
        (record ^ "bad = record { item = 1 ; item = 2 }\n")
        "[DuplicateFields] Duplicate field item in record")
