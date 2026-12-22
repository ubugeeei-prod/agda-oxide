let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer a binary function from independence and its diagonal"
    (fun () ->
      let source equation argument expected =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module Demo where

open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

use : (f : Nat → Nat → Nat) →
      ((x y : Nat) → %s) →
      ((x : Nat) → f x x ≡ suc x) → Nat
use f _ _ = f 0 1

sample : Nat
sample = use %s (λ x y → refl) (λ x → refl)

check : sample ≡ %d
check = refl
|}
          equation argument expected
      in
      let direct = source "f x y ≡ f y y" in
      accepts ~bare:true (direct "_" 2);
      accepts ~bare:true (source "f y y ≡ f x y" "_" 2);
      rejects ~bare:true (direct "_" 1) "!=<";
      rejects ~bare:true (direct "(λ x y → suc x)" 2) "!=<";
      rejects ~bare:true
        {|{-# OPTIONS --safe #-}
module Demo where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)

use : (f : Nat → Nat → Nat) → ((x y : Nat) → f x y ≡ f y y) → Nat
use f _ = f 0 1

sample : Nat
sample = use _ (λ x y → refl)
|}
        "unsolved metavariable");
  it "should compare complete pair calls through a field map" (fun () ->
      let source index image witness =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Bool
open import Agda.Builtin.List

Pair : Set
Pair = Σ (List Bool) (λ _ → Bool)
both : (List Bool → List Bool) → (Bool → Bool) → Pair → Pair
both f g (xs , b) = f xs , g b
first : (List Bool → List Bool) → Pair → Pair
first f = both f (λ x → x)
split : List Bool → Pair
split [] = [] , true
split (x ∷ xs) = first (x ∷_) (split xs)

data Seen : %s → Set where
  see : {xs : List Bool} → Seen (%s)
check : (xs : List Bool) → Seen (%s)
check xs = %s
|}
          index image image witness
      in
      accepts ~bare:true (source "Pair" "split xs" "see");
      rejects ~bare:true (source "Pair" "split xs" "see {[]}") "!=<";
      rejects ~bare:true
        (source "List Bool" "fst (split xs)" "see")
        "unsolved metavariable");
  it "should keep parameters of a retained pair until a map becomes a pattern"
    (fun () ->
      let options = "{-# OPTIONS --lossy-unification #-}\n" in
      let source next proof =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

sub : Set → Nat → Nat → Nat
sub P n = λ m → n + m

outer : Set → Nat → Σ Nat (λ _ → Nat → Nat)
outer P n = n , sub P n

postulate
  use : (P : Set) (g : Nat → Σ Nat (λ _ → Nat → Nat))
    → ((s : Nat → Nat) (x : Nat) → outer P (s x) ≡ g (s x))
    → %s Nat

test : Set → Nat
test P = use P _ (λ s x → refl)%s
|}
          next proof
      in
      let check image =
        source ("((x : Nat) → outer P " ^ image ^ " ≡ g x) →") " (λ x → refl)"
      in
      accepts ~bare:true ~options (check "x");
      rejects ~bare:true ~options (check "(suc x)") "!=";
      rejects ~bare:true ~options (source "" "") "unsolved metavariable");
  it "should infer a pair family with pruned section parameters" (fun () ->
      let source proof =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K --lossy-unification #-}
module Demo where
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Primitive using (Level; lsuc)
next : Set → Level → Level
next P u = lsuc u
R : Set → (Nat → Nat → Set) → Nat → Nat → Set
R P Q x y = Q x y
All : Set → (Nat → Nat → Set) → Nat → Set
All P Q x = (y : Nat) → R P Q x y
F : Set → (Nat → Nat → Set) → Nat → Set
F P Q n = Σ Nat (λ i → All P Q n)
data Wrap (l : Level) (A : Set) : Set where
  hold : A → Wrap l A
box : {A : Set} → A → A
box x = x
goal : (P : Set) (u : Level) (Q : Nat → Nat → Set) (f : ∀ x → Wrap (next P u) (F P Q x))
       (x : Nat) → Σ Nat (λ i → Wrap (next P u) (F P Q i))
goal P u Q f = aux
  where
    aux : Nat → _
    aux x = box (x , %s)
|}
          proof
      in
      accepts ~bare:true (source "f x");
      rejects ~bare:true (source "f (suc x)") "!=";
      rejects ~bare:true (source "_") "unsolved metavariable");
  it "should reconstruct a lifted unit in a pruned function body" (fun () ->
      let source eta carrier =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Bool using (Bool)
open import Agda.Primitive using (Level; _⊔_)
record Lift {a} (l : Level) (A : Set a) : Set (a ⊔ l) where
%s  constructor lift
  field lower : A
module D (a : Level) (F M : Set a → Set a) (eta : {A : Set a} → A → F A) where
  Stable : Set a → Set a
  Stable A = F A → A
  postulate law : {A : Set a} (s : Stable A) → (∀ x → s (eta x) ≡ x) → M A
  test : M (Lift a %s)
  test = law _ (λ x → refl)
|}
          eta carrier
      in
      accepts ~bare:true (source "" "⊤");
      rejects ~bare:true (source "" "Bool") "unsolved metavariable";
      rejects ~bare:true
        (source "  no-eta-equality\n" "⊤")
        "unsolved metavariable");
  it "should reconstruct a nested eta pair inside a unary constructor"
    (fun () ->
      let source last result =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality
P : Set
P = Σ Nat (λ _ → Σ Nat (λ _ → Nat))
data Wrap : Set where
  box : P → Wrap
pick : {F : Nat → Nat → Nat → Wrap} →
       ((p q : P) → F (fst p) (fst (snd p)) %s ≡ box p) →
       Wrap
pick {F} eq = F 0 1 2
w : Wrap
w = pick (λ p q → refl)
result : w ≡ box %s
result = refl
|}
          last result
      in
      let triple = "(0 , 1 , 2)" and last = "(snd (snd p))" in
      accepts ~bare:true (source last triple);
      rejects ~bare:true (source last "(0 , 2 , 1)") "!=";
      rejects ~bare:true (source "(snd (snd q))" triple) "unsolved metavariable";
      rejects ~bare:true (source "(fst (snd p))" triple) "unsolved metavariable");
  it "should solve a pruned function body only at an empty eta record"
    (fun () ->
      let source declaration =
        {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool)
|}
        ^ declaration
        ^ {|
data U : Set where
  u : U
unblock : (x : U) (P : U → Set) → P u → P x
unblock u _ p = p
postulate
  make : {A B : Set} (f : A → B) (g : B → A) →
         (∀ x → f (g x) ≡ x) → (∀ x → g (f x) ≡ x) → A → B
test : U → U → R
test x = make _ (λ _ → x) (λ _ → refl) (λ { u → unblock x (_≡ u) refl })
|}
      in
      accepts ~bare:true (source "record R : Set where\n  constructor r");
      let blocked decl =
        rejects ~bare:true (source decl) "unsolved metavariable"
      in
      blocked "record R : Set where\n  no-eta-equality\n  constructor r";
      blocked "record R : Set where\n  field bit : Bool";
      blocked "data R : Set where\n  r : R");
  it "should infer a projection independent of a rebuilt eta argument"
    (fun () ->
      let source body fields =
        {|
record Pair : Set₁ where
  constructor _,_
  field
    fst snd : Set
open Pair using (fst; snd)
postulate
  pick : (F : Set → Pair → Set) (x : Set) (q : Pair) → F x q
example : (p q : Pair) (f : Set → Set) → fst p
example p q f = pick (λ _ _ → |}
        ^ body ^ ") (f (fst p)) (" ^ fields ^ ")\n"
      in
      accepts ~bare:true (source "_" "fst q , snd q");
      rejects ~bare:true (source "_" "fst p , snd p") "unsolved metavariable";
      rejects ~bare:true (source "snd p" "fst q , snd q") "!=<");
  it "should infer a projected environment under inverted constructors"
    (fun () ->
      let source second =
        {|
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
record Pair : Set where
  constructor pair
  field
    fst : Nat
    snd : Nat → Nat
open Pair using (fst; snd)
Env = Nat → Pair
data D : Set where
  z : D
  wrap : D → D
  p : Env → D
tr : Env → Env
tr ρ n = pair (fst (ρ n)) (λ m → |}
        ^ second
        ^ {|)
mv : D → D
mv z = z
mv (wrap d) = wrap (mv d)
mv (p ρ) = p (tr ρ)
get : ∀ {x} → mv x ≡ mv x
get = refl
test : ∀ ρ → wrap (p (tr ρ)) ≡ wrap (p (tr ρ))
test ρ = get
|}
      in
      accepts ~bare:true (source "snd (ρ n) m");
      rejects ~bare:true (source "zero") "unsolved metavariable");
  it "should reconstruct a pair inside a tagged payload" (fun () ->
      let source fields payload result =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
Pair = Σ ℕ (λ _ → ℕ)
data Tagged : Set where
  tag : Σ ℕ (λ _ → Pair) → Tagged
build : (F : ℕ → ℕ → Tagged) →
        ((r s : Pair) → F %s ≡ tag (%s)) → Tagged
build F law = F 1 2
goal : Tagged
goal = build _ (λ r s → refl)
computes : goal ≡ tag (0 , (%s))
computes = refl
|}
          fields payload result
      in
      let direct = source "(fst r) (snd r)" in
      accepts (direct "0 , r" "1 , 2");
      accepts (source "(snd r) (fst r)" "0 , r" "2 , 1");
      rejects (direct "0 , r" "2 , 1") "!=<";
      rejects (direct "fst s , r" "1 , 2") "unsolved metavariable";
      rejects (source "(fst r) (snd s)" "0 , r" "1 , 2") "unsolved metavariable";
      rejects (source "(fst r) (fst r)" "0 , r" "1 , 2") "unsolved metavariable");
  it "should let an occurrence under a stuck call or a metavariable wait"
    (fun () ->
      (* Upstream's occurs check fails only for a strongly rigid occurrence.
         Pinned Agda 2.8.0 accepts [r] and [Indiscrete], and reports the
         metavariable of [q] as unsolved. *)
      let stuck =
        {|
f : ℕ → ℕ
f zero = zero
f (suc n) = n

p : {x : ℕ} → x ≡ f x → x ≡ zero → ℕ
p _ _ = 0
|}
      in
      accepts (stuck ^ "r : ℕ\nr = p refl refl\n");
      rejects (stuck ^ "q : _ ≡ zero → ℕ\nq = p refl\n") "unsolved metavariable";
      accepts
        {|
open import Agda.Builtin.Unit using (⊤)

record Lift (A : Set) : Set where
  constructor lift
  field lower : A

record Category (Obj : Set) : Set₁ where
  field
    _⇒_       : Obj → Obj → Set
    id        : ∀ {a} → a ⇒ a
    _∘_       : ∀ {a b c} → b ⇒ c → a ⇒ b → a ⇒ c
    identity² : ∀ {a} → (id {a} ∘ id) ≡ id

Indiscrete : (A : Set) → Category A
Indiscrete A = record
  { _⇒_       = λ _ _ → Lift ⊤
  ; id        = _
  ; _∘_       = _
  ; identity² = refl
  }
|};
      rejects "s : {x : ℕ} → x ≡ suc x → ℕ\ns _ = 0\n\nt : ℕ\nt = s refl\n"
        "!=<");
  it "should rule out an instance that makes a postponed equation fail"
    (fun () ->
      (* [_%_] reduces to [mod-helper], so [?m % ?o = o % (p * m)] waits.
         As upstream's [checkCandidateForMeta], each candidate for the
         irrelevant [NonZero ?o] retries it, which rules out
         [NonZero (p * m)]. *)
      accepts
        {|
open import Agda.Builtin.Unit using (⊤)

T : Bool → Set
T true = ⊤
T false = ⊥

not-zero : ℕ → Bool
not-zero zero = false
not-zero (suc _) = true

record NonZero (n : ℕ) : Set where
  field nonZero : T (not-zero n)

instance
  suc-nonzero : ∀ {n} → NonZero (suc n)
  suc-nonzero = _

infixl 7 _%_
_%_ : (dividend divisor : ℕ) .{{_ : NonZero divisor}} → ℕ
m % suc n = m + n

postulate
  lemma : ∀ m n .{{_ : NonZero n}} → m % n ≡ m * n
  %-congˡ : ∀ {m n o} .{{_ : NonZero o}} → m ≡ n → m % o ≡ n % o

test : ∀ m p o .{{_ : NonZero m}} .{{_ : NonZero (p * m)}} →
       o % (p * m) % m ≡ o * (p * m) % m
test m p o = %-congˡ (lemma o (p * m))
|});

  it "should infer the unique enum argument from a blocked type" (fun () ->
      let declarations =
        {|
data Choice : Set where first second third : Choice

Result : ℕ → Choice → ℕ → Set
Result _ first _ = ℕ
Result _ second _ = Bool
|}
      in
      let definition =
        {|
pass : ∀ {t} → Result 0 t 0 → Result 0 t 0
pass x = x

checked : ℕ → ℕ
checked = pass
|}
      in
      accepts (declarations ^ "Result _ third _ = ℕ → ℕ\n" ^ definition);
      rejects
        (declarations ^ "Result _ third _ = ℕ\n" ^ definition)
        "unsolved metavariable");
  let nominal_family =
    {|
data Kind : Set where first second : Kind
data Flag : Set where on off : Flag
data Selected : Set where selected : Selected
data Unselected : Set where unselected : Unselected
data Impossible : Set where impossible : Impossible

Pick : Flag → Set
Pick on = Selected
Pick off = Unselected

data Front (A : Set) : Set where front : Front A
data Back (A : Set) : Set where back : Back A
|}
  in
  it "should infer a unique datatype head before comparing its arguments"
    (fun () ->
      let source =
        nominal_family
        ^ {|
Shape : Kind → Set → Set
Shape first A = Front A
Shape second A = Back A

make : {k : Kind} {f : Flag} → Shape k (Pick f)
make {first} = front
make {second} = back

inferred : Front Selected
inferred = make

other : Back Unselected
other = make

explicit : Front Selected
explicit = make {first} {on}
|}
      in
      accepts source;
      rejects
        (source ^ "invalid : Front Impossible\ninvalid = make\n")
        (* Pinned Agda 2.8.0 inverts [Shape] and reports
           [Pick _f != Impossible]. *)
        "!=<");
  it "should leave two inputs with the same datatype head ambiguous" (fun () ->
      rejects
        (nominal_family
       ^ {|
Shape : Kind → Set → Set
Shape first A = Front A
Shape second A = Front A

make : {k : Kind} {f : Flag} → Shape k (Pick f)
make {first} = front
make {second} = front

ambiguous : Front Selected
ambiguous = make
|}
        )
        "unsolved metavariable");
  it
    "should keep an input whose datatype head still depends on another argument"
    (fun () ->
      rejects
        (nominal_family
       ^ {|
Other : Flag → Set
Other on = Front Selected
Other off = Back Unselected

Shape : Kind → Flag → Set
Shape first f = Front (Pick f)
Shape second f = Other f

make : {k : Kind} {f : Flag} → Shape k f
make {first} = front
make {second} {on} = front
make {second} {off} = back

ambiguous : Front Selected
ambiguous = make
|}
        )
        "unsolved metavariable");
  it "should not try each input of a family whose clauses share a head"
    (fun () ->
      (* Only [first] fits, but both clauses return [Tag], so pinned
         Agda 2.8.0 leaves [Result _c _A =< Tag One Two] blocked on [_c]. *)
      rejects
        {|
data Choice : Set where first second : Choice
data One : Set where one : One
data Two : Set where two : Two
data Tag (A B : Set) : Set where tag : Tag A B

Result : Choice → Set → Set
Result first A = Tag A One
Result second A = Tag One A

make : {c : Choice} {A : Set} → Result c A
make {first} = tag
make {second} = tag

checked : Tag One Two
checked = make
|}
        "unsolved metavariable");
  it "should infer an enum input through a checked map" (fun () ->
      let declarations =
        {|
data Code : Set where nat flag : Code
data Choice : Set where one two : Choice

Result : Code → Set
Result nat = ℕ
Result flag = Bool

as-code : Choice → Code
as-code one = nat
|}
      in
      let use =
        {|
pass : ∀ {c} → Result (as-code c) → Result (as-code c)
pass x = x

checked : ℕ → ℕ
checked = pass
|}
      in
      accepts (declarations ^ "as-code two = flag\n" ^ use);
      rejects
        (declarations ^ "as-code two = nat\n" ^ use)
        "unsolved metavariable");
  it "should infer the suffix of a blocked recursive witness from its arguments"
    (fun () ->
      (* While [find] has no clauses, both [append] calls are stuck on them
         and compared by their arguments, as upstream's [compareElims]
         ([0597]). The suffix is used, so the two suffixes are equated. *)
      let witness append_cases =
        {|
open import Agda.Builtin.Sigma using (Σ; _,_)

append : List Bool → List Bool → List Bool
|}
        ^ append_cases
        ^ {|
data Pointwise : List Bool → List Bool → Set where
  empty : Pointwise [] []
  step : ∀ {x y xs ys} → x ≡ y → Pointwise xs ys → Pointwise (x ∷ xs) (y ∷ ys)

data Inside : List Bool → Set where
  here : Inside (true ∷ [])
  there : ∀ {x xs} → Inside xs → Inside (x ∷ xs)

Witness : List Bool → Set
Witness source = Σ (List Bool) λ before → Σ (List Bool) λ after →
                 Σ Bool λ selected → Pointwise source (append before (selected ∷ after))

find : ∀ {xs} → Inside xs → Witness xs
find here = [] , [] , true , step refl empty
find (there {x} inside) =
  let before , _ , _ , proof = find inside
  in x ∷ before , _ , _ , step refl proof
|}
      in
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      accepts ~options
        (witness "append [] ys = ys\nappend (x ∷ xs) ys = x ∷ append xs ys\n");
      rejects ~options
        (witness
           "append [] ys = true ∷ []\nappend (x ∷ xs) ys = x ∷ append xs ys\n")
        "unsolved metavariable";
      rejects ~options
        (witness "append [] ys = ys\nappend (x ∷ xs) ys = x ∷ append ys xs\n")
        "unsolved metavariable";
      (* Each cons clause that does not copy the head onto the recursive
         append is refused, as Agda 2.8.0 refuses it. *)
      List.iter
        (fun cons ->
          rejects ~options
            (witness ("append [] ys = ys\nappend (x ∷ xs) ys = " ^ cons ^ "\n"))
            "")
        [ "x ∷ append xs xs"; "true ∷ append xs ys"; "append xs ys"; "x ∷ ys" ];
      (* Nothing depends on the order in which the list type declares its
         constructors. *)
      accepts ~options
        {|
open import Agda.Builtin.Sigma using (Σ; _,_)

data L : Set where
  _∷'_ : Bool → L → L
  nil : L

append : L → L → L
append nil ys = ys
append (x ∷' xs) ys = x ∷' append xs ys

data Pointwise : L → L → Set where
  empty : Pointwise nil nil
  step : ∀ {x y xs ys} → x ≡ y → Pointwise xs ys → Pointwise (x ∷' xs) (y ∷' ys)

data Inside : L → Set where
  here : Inside (true ∷' nil)
  there : ∀ {x xs} → Inside xs → Inside (x ∷' xs)

Witness : L → Set
Witness source = Σ L λ before → Σ L λ after →
                 Σ Bool λ selected → Pointwise source (append before (selected ∷' after))

find : ∀ {xs} → Inside xs → Witness xs
find here = nil , nil , true , step refl empty
find (there {x} inside) =
  let before , _ , _ , proof = find inside
  in x ∷' before , _ , _ , step refl proof
|});
  it "should infer parameter scope through nested datatypes" (fun () ->
      accepts
        {|
data Box (A : Set) : Set where box : A → Box A

wrap : ∀ {A : Set} → Box (Box A) → Box (Box A)
wrap v = v

read : Box (Box ℕ) → ℕ
read x = value x refl
  where
  value : ∀ v → wrap v ≡ v → ℕ
  value (box (box n)) proof = n

checked : read (box (box 7)) ≡ 7
checked = refl
|});
  it "should allow a signature's level to depend on a data index" (fun () ->
      let family =
        {|
open import Agda.Primitive using (Level; lsuc; lzero)

level : ℕ → Level
level zero = lzero
level (suc n) = lsuc (level n)

Family : (n : ℕ) → Set _
Family n = Set (level n)
|}
      in
      accepts (family ^ "at-one : Family 1\nat-one = Set\n");
      rejects
        (family ^ "bad : Set₁\nbad = (n : ℕ) → Family n\n")
        "Setω !=< Set₁")
