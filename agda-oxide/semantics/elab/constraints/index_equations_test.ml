let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer an index after copying a parameter into a pair" (fun () ->
      accepts ~bare:true
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; snd)
open import Agda.Builtin.Nat using (Nat)
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
same : {n : Nat} → n ≡ n
same = refl
law : (n : Nat) (p : Σ Nat (λ m → m ≡ n)) → n ≡ n
law n p = case snd p of λ { refl → same }
|});
  it "should infer an implicit argument from a surviving nested projection"
    (fun () ->
      accepts ~bare:true
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat; zero)
data At : Nat → Set where
  point : (n : Nat) → At n
Pack : Set
Pack = Σ Nat (λ x → Σ Nat (λ y → Σ (At x) (λ _ → x ≡ y)))
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
choose : {n : Nat} {p : At n} → Σ (Nat → Nat) (λ _ → At n → p ≡ p)
choose = (λ n → n) , (λ _ → refl)
checkIt : (p : Pack) → fst (snd (snd p)) ≡ fst (snd (snd p))
checkIt = λ (x , y , w , eq) → case eq of λ { refl → choose .snd w }
checkLaw : checkIt (zero , zero , point zero , refl) ≡ refl
checkLaw = refl
|});
  it "should refine a nested projection from an earlier sibling" (fun () ->
      let source equality result =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Nat using (Nat; zero; suc)
data At : Nat → Set where
  point : (n : Nat) → At n
Pack : Set
Pack = Σ Nat (λ x → Σ Nat (λ y → Σ (At y) (λ _ → %s)))
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
swap : (p : Pack) → At (%s)
swap = λ (x , y , w , eq) → case eq of λ { refl → w }
|}
          equality result
      in
      let computes =
        {|
law : swap (zero , zero , point zero , refl) ≡ point zero
law = refl
|}
      in
      accepts ~bare:true (source "x ≡ y" "fst p" ^ computes);
      accepts ~bare:true (source "y ≡ x" "fst p" ^ computes);
      rejects ~bare:true (source "x ≡ y" "suc (fst p)") "!=<";
      rejects ~bare:true (source "y ≡ y" "fst p")
        "cannot eliminate the reflexive equation";
      rejects ~bare:true
        (source "y ≡ suc y" "fst p")
        "cannot decide whether the constructor refl applies");
  it "should leave a nested projection of a no-eta record rigid" (fun () ->
      rejects ~bare:true
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
open import Agda.Builtin.Nat using (Nat)
record Inner (x : Nat) : Set where
  no-eta-equality
  constructor hold
  field
    index : Nat
    proof : x ≡ index
open Inner using (index; proof)
Pack : Set
Pack = Σ Nat Inner
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
bad : Pack → Nat
bad p = case proof (snd p) of λ { refl → index (snd p) }
|}
        "cannot decide whether the constructor refl applies");
  it "should infer the carrier after refining a point to a local application"
    (fun () ->
      let source ?(eta = "") ?(hidden = "T") clause =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
record P : Set₁ where
  %s
  constructor pt
  field A : Set
        a : A
open P using (A; a)
same : {%s : Set} (x : T) → x ≡ x
same x = refl
%s
|}
          eta hidden clause
      in
      let forward =
        {|
test : {X Y : P} (f : A X → A Y) → f (a X) ≡ a Y → a Y ≡ a Y
test {X} f refl = same (f (a X))|}
      in
      accepts ~bare:true (source forward);
      accepts ~bare:true
        (source
           {|
test : {X Y : P} (f : A X → A Y) → a Y ≡ f (a X) → a Y ≡ a Y
test {X} f refl = same (f (a X))|});
      rejects ~bare:true
        (source ~eta:"no-eta-equality" forward)
        "cannot decide whether the constructor refl applies";
      rejects ~bare:true
        (source ~hidden:"Ghost T" forward)
        "unsolved metavariable";
      rejects ~bare:true
        (source
           {|
test : {Y : P} (f : A Y → A Y) → f (a Y) ≡ a Y → a Y ≡ a Y
test {Y} f refl = same (a Y)|})
        "cannot decide whether the constructor refl applies";
      rejects ~bare:true
        (source
           {|
test : {X Y : P} (f : A X → A Y) (z : A Y) → f (a X) ≡ a Y → a Y ≡ a Y
test f z refl = same z|})
        "!=<");
  it "should infer a witness type after a call fixes the first field" (fun () ->
      let source body =
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; fst; snd)
open import Agda.Builtin.Nat using (Nat; zero; suc)
step : Nat → Nat
step zero = zero
step (suc n) = n
same : {A : Set} (x : A) → x ≡ x
same x = refl
|}
        ^ body
      in
      accepts ~bare:true
        (source
           {|
keep : {B : Nat → Set} (p : Σ Nat B) (f : Nat → Nat) (x : Nat) →
       fst p ≡ f (suc x) → snd p ≡ snd p
keep p f x refl = same (snd p)
blocked : {B : Nat → Set} (p : Σ Nat B) (x : Nat) →
          fst p ≡ step x → snd p ≡ snd p
blocked p x refl = same (snd p)
two : {B : Nat → Set} (p q : Σ Nat B) (f : Nat → Nat) (x y : Nat) →
      fst p ≡ f x → f y ≡ fst q → x ≡ x
two p q f x y refl refl = same x
|});
      rejects ~bare:true
        (source
           {|
bad : {B : Nat → Set} (p : Σ Nat B) (x : Nat) (q : B (fst p)) →
      fst p ≡ step x → snd p ≡ q
bad p x q refl = same (snd p)
|})
        "!=<";
      rejects ~bare:true
        (source
           {|
bad : {B : Nat → Set} (p : Σ Nat B) (f : Nat → Nat) (x : Nat) (q : B (fst p)) →
      fst p ≡ f (suc x) → snd p ≡ q
bad p f x q refl = same (snd p)
|})
        "!=<";
      rejects ~bare:true
        (source
           {|
bad : {B : Nat → Set} (p : Σ Nat B) (f : Nat → Nat) (x : Nat) →
      fst p ≡ f (suc x) → fst p ≡ f x
bad p f x refl = same (f (suc x))
|})
        "!=<");
  it "should infer a length after refining the first projection to a cons"
    (fun () ->
      let source implicit target =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

size : List Nat → Nat
size [] = zero
size (_ ∷ xs) = suc (size xs)

Vec : Nat → Set
Vec n = Σ (List Nat) (λ xs → size xs ≡ n)
data Has : List Nat → Set where
  cons : ∀ {x xs} → Has (x ∷ xs)

same : {%s : Nat} → n ≡ n
same = refl
drop : (v : Vec 1) → Has (fst v) → Vec %s
drop v cons = [] , same
inspect : {T : Set} (x : T) → x ≡ x
inspect x = refl
keep : (v : Vec 1) → Has (fst v) → snd v ≡ snd v
keep v cons = inspect (snd v)
|}
          implicit target
      in
      accepts ~bare:true (source "n" "0");
      rejects ~bare:true (source "n" "1") "!=<";
      rejects ~bare:true (source "ghost n" "0") "unsolved metavariable");
  it "should refine one field of an eta record and keep its other fields"
    (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      let prefix =
        {|
open import Agda.Builtin.Sigma

transport-field : ∀ {A : Set} (B : A → Set) {x y} → x ≡ y → B x → B y
transport-field B refl value = value
|}
      in
      accepts ~options
        (prefix
       ^ {|
module _ {A : Set} {B : A → Set} {p@(x , u) q@(y , v) : Σ A B} where
  from-fields : Σ (x ≡ y) (λ eq → transport-field B eq u ≡ v) → p ≡ q
  from-fields (refl , refl) = refl
|}
        );
      rejects ~options
        (prefix
       ^ {|
module _ {p@(x , u) q@(y , v) : Σ ℕ (λ _ → ℕ)} where
  not-enough : x ≡ y → p ≡ q
  not-enough refl = refl
|}
        )
        "!=<");
  it
    "should refine a dependent field to a stuck application in either direction"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      (* Reduced from agda-unimath's fibers-of-maps. After matching the
         first refl, the type of p mentions fst t. Solving snd t must keep
         that dependency without treating append p refl as p. *)
      let fiber =
        {|
open import Agda.Builtin.Sigma

Fiber = Σ ℕ (λ x → zero ≡ x)
append : {x y z : ℕ} → x ≡ y → y ≡ z → x ≡ z
append refl q = q

Eq : Fiber → Fiber → Set
Eq s t = Σ (fst s ≡ fst t) (λ a → snd t ≡ append (snd s) a)
|}
      in
      accepts ~options
        (fiber
       ^ {|
forward : {s t : Fiber} → Eq s t → t ≡ (fst s , append (snd s) refl)
forward {x , p} (refl , refl) = refl

backward : {s t : Fiber} → Σ (fst s ≡ fst t) (λ a → append (snd s) a ≡ snd t) →
           t ≡ (fst s , append (snd s) refl)
backward {x , p} (refl , refl) = refl
|}
        );
      rejects ~options
        (fiber
       ^ {|
wrong : {s t : Fiber} → Eq s t → s ≡ t
wrong {x , p} (refl , refl) = refl
|}
        )
        "!=<";
      rejects ~options
        (fiber
       ^ {|
cycle : {t : Fiber} → snd t ≡ append (snd t) refl → ℕ
cycle refl = 0
|}
        )
        "cannot decide whether the constructor refl applies";
      (* A reference to snd t can also hide in the types of f and u. *)
      rejects ~options
        (fiber
       ^ {|
indirect : {t : Fiber} (f : snd t ≡ snd t → zero ≡ fst t) (u : snd t ≡ snd t) →
           snd t ≡ append (f u) refl → ℕ
indirect f u refl = 0
|}
        )
        "cannot decide whether the constructor refl applies");
  it "should solve a field for an applied variable without introducing a cycle"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let pair = "open import Agda.Builtin.Sigma\nPair = Σ ℕ (λ _ → ℕ)\n" in
      accepts ~options
        (pair
       ^ {|
apply : (f : ℕ → ℕ) {t : Pair} → f (fst t) ≡ snd t → snd t ≡ f (fst t)
apply f refl = refl
|}
        );
      rejects ~options
        (pair
       ^ {|
cycle : (f : ℕ → ℕ) {t : Pair} → f (snd t) ≡ snd t → ℕ
cycle f refl = 0
|}
        )
        "cannot decide whether the constructor refl applies";
      rejects ~options
        {|
record R : Set where
  no-eta-equality
  field key : ℕ
open R
noeta : (f : ℕ → ℕ) {t : R} → key t ≡ f zero → ℕ
noeta f refl = 0
|}
        "cannot decide whether the constructor refl applies");
  it "should preserve the first refinement when solving fields in reverse order"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let triple =
        {|
record Triple : Set where
  constructor triple
  field left middle right : ℕ
open Triple
|}
      in
      accepts ~options
        (triple
       ^ {|
same : {p q : Triple} → right p ≡ right q → middle p ≡ middle q → left p ≡ left q → p ≡ q
same refl refl refl = refl
|}
        );
      rejects ~options
        (triple
       ^ "bad : {p q : Triple} → right p ≡ right q → p ≡ q\nbad refl = refl\n")
        "!=<");
  it
    "should keep a dependent payload when a constructor determines the first \
     field" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let choice directive =
        "record Choice (P : Bool → Set) : Set where\n" ^ directive
        ^ {|
  constructor choose
  field
    tag : Bool
    payload : P tag
open Choice
|}
      in
      let body =
        {|
keep : ∀ {P} (d : Choice P) → tag d ≡ true → P true
keep d refl = d .payload

keep-β : ∀ {P : Bool → Set} (x : P true) → keep (choose {P} true x) refl ≡ x
keep-β x = refl

reverse : ∀ {P} (d : Choice P) → false ≡ tag d → P false
reverse d refl = d .payload

via-with : ∀ {P} (d : Choice P) → tag d ≡ true → tag d ≡ true
via-with d p with d | p
... | _ | refl = refl
|}
      in
      accepts ~options (choice "" ^ body);
      rejects ~options
        (choice "  no-eta-equality\n" ^ body)
        "cannot decide whether the constructor refl applies";
      rejects ~options
        (choice ""
       ^ "bad : ∀ {P} (d : Choice P) → tag d ≡ true → P false\n\
          bad d refl = d .payload\n")
        "!=<";
      rejects ~options
        (choice ""
       ^ {|
bad : (d : Choice (λ _ → Bool)) → tag d ≡ true → payload d ≡ true
bad d refl = refl
|}
        )
        "!=<";
      rejects ~options
        (choice ""
       ^ "bad : ∀ {P} (d : Choice P) → tag d ≡ true → P true\nbad d ()\n")
        "the constructor refl applies");
  it "should refine a shared first field without identifying the two families"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let pairs =
        {|
open import Agda.Builtin.Sigma

module Compare {I : Set} (A B : I → Set)
               ((x , u) : Σ I A) ((y , v) : Σ I B) where
|}
      in
      accepts ~options
        (pairs
       ^ {|
  align : x ≡ y → B y → B x
  align refl w = w

  keep : x ≡ y → B x
  keep refl = v

  reverse : y ≡ x → A x → A y
  reverse refl w = w
|}
        );
      rejects ~options (pairs ^ "  bad : x ≡ y → B x\n  bad refl = u\n") "!=<";
      rejects ~options
        (pairs ^ "  bad : x ≡ y → x ≡ y → ℕ\n  bad refl refl = 0\n")
        "cannot eliminate the reflexive equation";
      let witness =
        pairs
        ^ {|
  data Witness : I → Bool → Set where
    hit : Witness x true
|}
      in
      accepts ~options (witness ^ "  empty : Witness y false → ℕ\n  empty ()\n");
      rejects ~options
        (witness ^ "  bad : Witness y true → ℕ\n  bad ()\n")
        "the constructor hit applies");
  it "should require eta when matching keys at distinct record parameters"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let record directive =
        "record Bundle (A : Set) : Set where\n" ^ directive
        ^ {|
  constructor make
  field
    key : ℕ
    content : A
open Bundle
same : (x : Bundle ℕ) (y : Bundle Bool) → key x ≡ key y → ℕ
same x y refl = key x
|}
      in
      accepts ~options (record "");
      rejects ~options
        (record "  no-eta-equality\n")
        "cannot decide whether the constructor refl applies");
  it "should refine only the selected fields across distinct projections"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let pair =
        {|
record Pair : Set where
  constructor pair
  field left right : ℕ
open Pair
|}
      in
      accepts ~options
        (pair
       ^ {|
swap : {p q : Pair} → right p ≡ left q → left p ≡ right q → p ≡ pair (right q) (left q)
swap refl refl = refl
sym : {p q : Pair} → left q ≡ right p → right p ≡ left q
sym refl = refl
|}
        );
      rejects ~options
        (pair
       ^ "bad : {p q : Pair} → right p ≡ left q → left p ≡ right q\n\
          bad refl = refl\n")
        "!=<";
      rejects ~options
        (pair
       ^ "bad : {p q : Pair} → right p ≡ left q → right p ≡ left q → ℕ\n\
          bad refl refl = 0\n")
        "cannot eliminate the reflexive equation";
      let other = pair ^ "record Other : Set where\n  field fst snd : ℕ\n" in
      let compare field =
        other ^ "same : {p : Pair} {q : Other} → left p ≡ Other.fst q → Other."
        ^ field ^ " q ≡ left p\nsame refl = refl\n"
      in
      accepts ~options (compare "fst");
      rejects ~options (compare "snd") "!=<");
  it "should compare the selected field types across different record shapes"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let records =
        {|
record Tagged : Set where
  field
    number : ℕ
    flag : Bool
record Count : Set where
  field count : ℕ
open Tagged
open Count
|}
      in
      accepts ~options
        (records
       ^ {|
same : {p : Tagged} {q : Count} → number p ≡ count q → count q ≡ number p
same refl = refl
back : {p : Tagged} {q : Count} → count q ≡ number p → number p ≡ count q
back refl = refl
|}
        );
      rejects ~options
        (records
       ^ "bad : {p : Tagged} {q : Count} → number p ≡ count q → flag p ≡ true\n\
          bad refl = refl\n")
        "!=<";
      rejects ~options:"{-# OPTIONS --without-K --erasure #-}\n"
        (records
       ^ {|
same : (@0 p : Tagged) {q : Count} → number p ≡ count q → count q ≡ number p
same p refl = refl
|}
        )
        "cannot decide whether the constructor refl applies");
  it "should require eta and independent fields for cross-projection refinement"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let record directive extra =
        "record R : Set where\n" ^ directive ^ "  constructor r\n"
        ^ "  field\n    left right : ℕ\n" ^ extra ^ "open R\n"
        ^ "bad : {p q : R} → right p ≡ left q → left p ≡ right q\n\
           bad refl = refl\n"
      in
      rejects ~options
        (record "  no-eta-equality\n" "")
        "cannot decide whether the constructor refl applies";
      rejects ~options
        (record "" "    evidence : left ≡ left\n")
        "cannot decide whether the constructor refl applies");
  it "should define a record slot that one field equation determines" (fun () ->
      (* Matching makes [Y] the value [lift (lower X)], which mentions no
         other field of [Y]: new metavariables no longer take [Y]. Pinned
         Agda 2.8.0 accepts. *)
      let options = "{-# OPTIONS --without-K #-}\n" in
      let lift =
        {|
record Lift (A : Set) : Set where
  constructor lift
  field lower : A
open Lift

data Q : ℕ → ℕ → Set where
  q : ∀ {i} → Q i i
|}
      in
      accepts ~options
        (lift
       ^ {|
same : {X Y : Lift ℕ} → lower X ≡ lower Y → Q (lower X) (lower Y)
same refl = q

named : {X Y : Lift ℕ} → lower X ≡ lower Y → Q (lower X) (lower Y)
named {Y = Y} refl = q {lower Y}
|}
        );
      rejects ~options
        (lift
       ^ {|
other : {X Y : Lift ℕ} → lower X ≡ lower Y → Q (lower X) (suc (lower Y))
other refl = q
|}
        )
        "!=<");
  it "should ensure that equations between stuck terms are undecided" (fun () ->
      rejects {|
f : (g : ℕ → ℕ) (m n : ℕ) → g m ≡ g n → ℕ
f g m n refl = 0
|}
        "cannot decide whether the constructor refl applies");
  it "should decide literal indices against literals and constructors"
    (fun () ->
      accepts
        {|
open import Agda.Builtin.String

two-zero : 2 ≡ zero → ⊥
two-zero ()

zero-suc : ∀ {n} → 0 ≡ suc n → ⊥
zero-suc ()

two-three : 2 ≡ 3 → ⊥
two-three ()

peel : ∀ {n} → 3 ≡ suc n → n ≡ 2
peel refl = refl

zero-zero : 0 ≡ zero → ℕ
zero-zero refl = 0

same : 2 ≡ 2 → ℕ
same refl = 0

strings : "a" ≡ "b" → ⊥
strings ()
|});
  it "should leave an occurrence under a stuck function undecided" (fun () ->
      rejects {|
grow : (n : ℕ) → n ≡ n + 1 → ⊥
grow n ()
|} "n occurs in n + 1");
  it "should compare a natural literal index with zero and successor" (fun () ->
      (* Splitting [V 1] excludes [z] by [zero ≠ 1], as in Agda. *)
      accepts
        {|
data V : ℕ → Set where
  z : V zero
  s : ∀ {n} → V n → V (suc n)
f : V 0 → ℕ
f z = 0
g : V 1 → ℕ
g (s z) = 1
h : V 2 → ℕ
h (s (s z)) = 2
|});
  it "should strip size successors against ∞ and variables" (fun () ->
      accepts ~options:"{-# OPTIONS --sized-types #-}\n"
        {|
open import Agda.Builtin.Size
data SN : Size → Set where
  zero : ∀ {i} → SN (↑ i)
  suc : ∀ {i} → SN i → SN (↑ i)
f : SN ∞ → ℕ
f zero = 0
f (suc n) = suc (f n)
g : (i : Size) → SN (↑ i) → ℕ
g i zero = 0
g i (suc n) = 1
h : (i : Size) → SN i → ℕ
h i zero = 0
h i (suc n) = 1
|})
