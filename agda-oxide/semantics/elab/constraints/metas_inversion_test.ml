let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer a composition inside a rigid argument after pruning"
    (fun () ->
      let options =
        "{-# OPTIONS --safe --without-K --lossy-unification #-}\n"
      in
      let source maps result =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
module _ (A : Set) (f g : A → A) (k : (A → A) → A) where
  comp : A → (A → A) → (A → A) → A → A
  comp u r s = λ x → r (s x)
  pick : {h : A} → ((u : A) → h ≡ k (comp u %s)) → A
  pick {h} _ = h
  test : A
  test = pick (λ _ → refl)
  exact : test ≡ k (λ y → %s)
  exact = refl
|}
          maps result
      in
      accepts ~bare:true ~options (source "f g" "f (g y)");
      rejects ~bare:true ~options (source "f g" "g (f y)") "!=<";
      List.iter
        (fun maps ->
          rejects ~bare:true ~options (source maps "f (g y)")
            "unsolved metavariable")
        [ "f (λ _ → u)"; "(λ _ → u) g" ]);
  it "should prune a fresh variable trapped under a neutral case split"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let prelude =
        {|open import Agda.Primitive
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
record U {a : Level} : Set a where
  constructor tt
data _⊕_ {a b : Level} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  l : A → A ⊕ B
  r : B → A ⊕ B
ap : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f refl = refl
unit : ∀ {a} (x y : U {a}) → x ≡ y
unit x y = refl
open import Agda.Builtin.Bool
|}
      in
      let source right =
        prelude
        ^ Printf.sprintf
            {|test : (v : Level) → U {v} ⊕ U {v}
test v = ψ true
 where
  φ : U ⊕ U → Bool
  φ (l x) = true
  φ (r x) = %s
  ψ : (p : Bool) → U ⊕ U
  ψ true = l tt
  ψ false = r tt
  ψφ : (z : U ⊕ U) → ψ (φ z) ≡ z
  ψφ (l x) = ap l (unit tt x)
  ψφ (r x) = ap r (unit tt x)
|}
            right
      in
      accepts ~bare:true ~options (source "false");
      rejects ~bare:true ~options (source "true") "!=<";
      rejects ~bare:true ~options
        (prelude
       ^ {|
test : (v : Level) → U {v}
test v = ψ true
 where
  φ : U → Bool
  φ x = true
  ψ : (p : Bool) → U
  ψ p = tt
  ψφ : (z : U) → ψ (φ z) ≡ z
  ψφ x = ap (λ z → z) (unit tt x)
|}
        )
        "unsolved metavariable");
  it "should infer an omitted domain in Setω from a signature or record value"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source rest =
        {|
open import Agda.Primitive using (Level; lsuc; Setω)
record R (l : Level) : Set (lsuc l) where
  field A : Set l
record E (r : (l : Level) → R l) : Set where
|}
        ^ rest
      in
      accepts ~options
        (source
           {|
test : ∀ {l r} → E r → R l
test {l} {r} _ = r l

record P : Setω where
  field T : (l : Level) → Set l
pack : ∀ t → P
pack t = record { T = t }
|});
      rejects ~options
        (source "small : Set₁\nsmall = ∀ r → E r")
        "Setω !=< Set₁";
      rejects ~options
        (source "record Small : Set₁ where\n  field f : ∀ r → E r")
        "Setω !=< Set";
      rejects ~options
        (source "test : ∀ {l} (r : Set) → E r → R l\ntest _ _ = _")
        "Set !=<";
      rejects ~options
        (source "test : ∀ {l r} → E r → R l\ntest {l} {r} _ = r")
        "!=< R";
      rejects ~options
        (source "test : ∀ {l r} → R l → R l\ntest x = x")
        "unsolved metavariable");
  it "should preserve a rigid level among open codomain levels" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      (* Reduced from agda-unimath's universal-property-truncation. The
         level of Pred h needs inference. A rigid occurrence of l in the
         domain of C still makes the enclosing product live in Setω. *)
      let source universe carrier =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level; _⊔_; Setω)
open import Agda.Builtin.Sigma
Pred : {a b : Level} {A : Set a} {B : Set b} → (A → B) → Set (a ⊔ b)
Pred {A = A} {B} f = A → B

goal : %s
goal = {l : Level} (C : %s) → Σ (ℕ → C) (λ h → Pred h)
|}
          universe carrier
      in
      accepts ~options (source "Setω" "Set l");
      accepts ~options (source "Set₁" "Set");
      rejects ~options (source "Set₁" "Set l") "!=<";
      rejects ~options (source "Setω" "Set") "!=<");

  it "should infer a predicate universe from the sort of its domain" (fun () ->
      (* The argument domain is Nat → Set ?b. Its sort supplies lsuc ?b
         even while ?b itself is unknown. *)
      let source sort value =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ)

type : ∀ {a b} {A : Set a} → (A → Set b) → Set (a ⊔ b)
type {A = A} P = Σ A P

postulate
  is-initial : {b : Level} → (Nat → Set b) → Set b

initial : (b : Level) → %s
initial b = %s
|}
          sort value
      in
      let small = source "Set (lsuc b)" in
      accepts ~bare:true (small "type is-initial");
      accepts ~bare:true (small "type (λ X → is-initial X)");
      rejects ~bare:true (small "type (is-initial {lsuc b})") "!=<";
      rejects ~bare:true (small "type {A = Nat} is-initial") "!=<";
      rejects ~bare:true
        (source "Set b" "type is-initial")
        "unsolved metavariable";
      rejects ~bare:true (small "type _") "unsolved metavariable");

  it "should fix the level of a function type once its codomain is known"
    (fun () ->
      (* The type [B → A] of [_≡_] is solved while the universe of [A] is
         still open, so its sort can be read only after [!] puts [A] in
         [Set]. Agda compares the sort when it solves the type. Pinned Agda
         2.8.0 accepts both modules. *)
      accepts
        {|
postulate
  B : Set
  ! : {A : Set} → B → A

T : Set₁
T = ∀ {A} (f : B → A) → ! ≡ f
|};
      accepts
        {|
record IsInitial (B : Set) : Set₁ where
  field
    ! : {A : Set} → B → A
    !-unique : ∀ {A} (f : B → A) → ! ≡ f
|});

  it "should compare calls of a function declared ahead of its clauses"
    (fun () ->
      (* Agda 2.8.0 does not wait for [Coeff]'s clauses to solve [i]. *)
      accepts
        {|
data Flat : ℕ → Set
Coeff : ℕ → Set
Normalised : ∀ {i} → List (Coeff i) → Set

data Flat where
  K : Flat zero
  S : ∀ {n} (xs : List (Coeff n)) {xn : Normalised xs} → Flat (suc n)

Coeff n = Flat n

Normalised _ = ℕ
|};
      (* Nor does it wait to find that the arguments differ. *)
      rejects
        {|
F : ℕ → Set

postulate x : F (suc zero)

G : F zero → Set
G y = ℕ

z : Set
z = G x

F n = ℕ
|}
        "F 1 !=< F 0";
      (* A call stuck on another function's missing clauses is neutral
         too: [fresh _ (fromList rs)] and [fresh r (fromList rs)] agree
         when their arguments do, as in Data.List.Fresh. The first argument
         of [fresh] is compared only when a clause uses it. *)
      let fresh result =
        {|
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

data ⊤ : Set where
  tt : ⊤

module _ (A : Set) (R : A → A → Set) where
  data Fresh : Set
  fresh : A → Fresh → Set

  data Fresh where
    [] : Fresh
    cons : (x : A) (xs : Fresh) → fresh x xs → Fresh

  fresh a [] = ⊤
  fresh a (cons x xs _) = |}
        ^ result
        ^ {|

  fromList : List A → Fresh

  postulate
    fromList-# : (x : A) (xs : List A) → fresh x (fromList xs)

  fromList [] = []
  fromList (r ∷ rs) = cons _ (fromList rs) (fromList-# r rs)
|}
      in
      accepts (fresh "R a x × fresh a xs");
      rejects (fresh "fresh a xs") "unsolved metavariable");

  it "should preserve argument polarity through a function type alias"
    (fun () ->
      let example arrow body argument =
        {|
data Unit : Set where
  tt : Unit

postulate A B : Set

Drop : Set → Set₁
Drop _ = Set

Arrow : Set₁
Arrow = |}
        ^ arrow ^ {|

Family : Unit → Arrow
Family tt X = |} ^ body
        ^ {|

postulate
  u : Unit
  f : (Z : Set) → Family u Z

v : Family u B
v = f |}
        ^ argument ^ "\n"
      in
      let simple = example "Set → Set" in
      rejects ~bare:true (simple "A" "_") "unsolved metavariable";
      accepts ~bare:true (simple "A" "A");
      accepts ~bare:true (simple "X" "_");
      (* The result mentions X even though Drop X reduces to Set. *)
      rejects ~bare:true (example "(X : Set) → Drop X" "A" "A") "!=<");

  it "should infer a witness used by an empty eta-record split" (fun () ->
      let example impossible clause =
        {|
data Empty : Set where

record Unit : Set where
  constructor unit

record Hidden (A : Set) : Set where
  constructor hide
  field .witness : A

data Decision : Set where
  no yes : Decision

choose : Bool → Decision
choose true = yes
choose false = no

Witness : Decision → Set
Witness no = Hidden |}
        ^ impossible
        ^ {|
Witness yes = Unit

number : {d : Decision} → Witness d → ℕ
number {no} |}
        ^ clause
        ^ {|
number {yes} _ = zero

index : (b : Bool) → {w : Witness (choose b)} → ℕ
index b {w} = number {d = choose b} w

data Trace : ℕ → Set where
  known : (n : ℕ) → Trace n

test : (b : Bool) {w : Witness (choose b)} → Trace (index b)
test b {w} = known (number {d = choose b} w)
|}
      in
      accepts (example "Empty" "()");
      rejects (example "Unit" "(hide _) = suc zero") "unsolved metavariable");
  it "should skip the arguments a recursive call only passes on" (fun () ->
      (* Upstream's polarity: [go]'s where-module parameters reach it only
         through its own recursive call, so they are nonvariant and the
         two stuck calls agree. *)
      accepts
        {|
data Fin : ℕ → Set where
  zero : ∀ {n} → Fin (suc n)
  suc : ∀ {n} → Fin n → Fin (suc n)

data _≤′_ (m : ℕ) : ℕ → Set where
  ≤′-refl : m ≤′ m
  ≤′-step : ∀ {n} → m ≤′ n → m ≤′ suc n

space : ∀ {n} → Fin n → ℕ
space f = suc (go f)
  where
  go : ∀ {n} → Fin n → ℕ
  go {suc n} zero = n
  go (suc x) = go x

space≤′n : ∀ {n} (x : Fin n) → space x ≤′ n
space≤′n zero = ≤′-refl
space≤′n (suc x) = ≤′-step (space≤′n x)
|};
      (* Nothing then determines the skipped argument. *)
      rejects
        {|
f : ℕ → ℕ → ℕ
f zero m = zero
f (suc n) m = f n m

postulate
  k : ℕ
  P : ℕ → Set
  g : ∀ n m → P (f n m)

h : ∀ n → P (f n k)
h n = g n _
|}
        "unsolved metavariable");

  it "should follow unchanged captures through a recursive pattern lambda"
    (fun () ->
      let program branch =
        {|
case_of_ : ∀ {A B : Set} → A → (A → B) → B
case x of f = f x

go : ℕ → Bool → ℕ → ℕ
go k b = aux
  where
  aux : ℕ → ℕ
  aux zero = zero
  aux (suc n) = case b of λ where
    false → aux n
    true → |}
        ^ branch
        ^ {|

same : (b : Bool) (n : ℕ) → go zero b n ≡ go (suc zero) b n
same b n = refl
|}
      in
      accepts (program "suc (aux n)");
      rejects (program "suc k") "!=<";
      rejects (program "case b of λ _ → k") "!=<");

  it "should compare a stuck call with one blocked on a metavariable" (fun () ->
      (* Every clause of [F] returns a known head or a bare pattern
         variable, so Agda 2.8.0 inverts it and compares the arguments. *)
      let family body =
        {|
F : ℕ → Set₁ → Set₁
F zero b = b
F (suc n) b = |} ^ body
        ^ {|

postulate g : ∀ n → F n Set → Set

h : ∀ {n} → F n Set → Set
h = g _
|}
      in
      accepts (family "ℕ → F n b");
      (* A clause that returns another stuck call hides its head. *)
      rejects (family "F n b") "unsolved metavariable";
      (* The argument a clause returns must have a head of its own that is
         not the same function: [select c r] could reduce to either side. *)
      let selection argument other =
        {|
data Choice : Set where chosen : Choice

select : Choice → Set → Set
select chosen r = r

postulate
  c : Choice
  r : Set
  g : (h : Choice) → select h |}
        ^ argument ^ {| → Set

f : |} ^ other ^ {| → Set
f = g _
|}
      in
      accepts (selection "r" "select c r");
      rejects
        (selection "(select c r)" "select c (select c r)")
        "unsolved metavariable");
  it "should recognize a constructor passed through an application alias"
    (fun () ->
      let setup =
        {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

data Tree : Set where
  tree : Nat → Tree

apply : {A B : Set} → (A → B) → A → B
apply f x = f x

via : {A B : Set} → (A → B) → A → B
via = apply
|}
      in
      let goal fn argument =
        setup ^ {|
insert : Tree → Tree
insert (tree n) = |} ^ fn
        ^ {| tree (suc n)

witness : {t : Tree} → insert t ≡ insert t
witness = refl

test : (s : Tree) → insert s ≡ insert s
test s = witness|}
        ^ argument ^ "\n"
      in
      accepts ~bare:true (goal "apply" "");
      accepts ~bare:true (goal "via" "");
      rejects ~bare:true (goal "via" " {tree zero}") "!=<";
      rejects ~bare:true
        (setup
       ^ {|
insert : (Tree → Tree) → Tree → Tree
insert f (tree n) = via f (tree n)

witness : {f : Tree → Tree} {t : Tree} → insert f t ≡ insert f t
witness = refl

test : (f : Tree → Tree) (s : Tree) → insert f s ≡ insert f s
test f s = witness {f}
|}
        )
        "unsolved metavariable");

  (* The conformance programs of record 0525. Pinned Agda 2.8.0 gives the
     same answer to each. *)
  it "should invert a blocked call only through its single candidate clause"
    (fun () ->
      let three =
        "data Three : Set where a b c : Three\n\n\
         f : ℕ → Three\n\
         f zero = a\n\
         f (suc n) = b\n\n\
         two : ℕ → Three\n\
         two zero = a\n\
         two (suc n) = two n\n\n\
         h : ℕ → Three\n\
         h zero = a\n\
         h (suc n) = two n\n"
      in
      let goal type_ = three ^ "x : " ^ type_ ^ "\nx = refl\n" in
      accepts (goal "f _ ≡ a");
      (* The successor clause is the candidate, and [n] stays free. *)
      rejects (goal "f _ ≡ b") "unsolved metavariable";
      (* Both clauses can return [a]: the recursive one has an unknown head. *)
      rejects (goal "two _ ≡ a") "unsolved metavariable";
      rejects (goal "h _ ≡ a") "unsolved metavariable";
      rejects (goal "f _ ≡ c") "!=<";
      (* The unknown clause is the only candidate. It unfolds to [two _n],
         which waits for [_n]. *)
      rejects (goal "h _ ≡ b") "unsolved metavariable";
      (* A single-clause function is unfolded, as upstream's [reduceHead]
         does, so [k n] has the head [c]. *)
      rejects
        (three
       ^ "k : ℕ → Three\n\
          k _ = c\n\n\
          g : ℕ → Three\n\
          g zero = a\n\
          g (suc n) = k n\n\n\
          x : g _ ≡ b\n\
          x = refl\n")
        "!=<";
      accepts
        (three
       ^ "k : ℕ → Three\n\
          k _ = c\n\n\
          g : ℕ → Three\n\
          g zero = a\n\
          g (suc n) = k n\n\n\
          x : g _ ≡ a\n\
          x = refl\n"));
  it "should fix a constructor's index argument when it inverts a clause"
    (fun () ->
      (* Upstream's clause has a dot pattern for [n] in [suc {n} zero], so
         inverting [g] through its second clause leaves nothing unknown.
         Pinned Agda 2.8.0 accepts. *)
      let fin =
        {|
data Fin : ℕ → Set where
  fzero : {n : ℕ} → Fin (suc n)
  fsuc  : {n : ℕ} → Fin n → Fin (suc n)

data Two : Set where
  a b : Two

g : Fin 2 → Two
g fzero = a
g (fsuc fzero) = b
|}
      in
      accepts (fin ^ "x : g _ ≡ b\nx = refl\n");
      accepts (fin ^ "y : g _ ≡ a\ny = refl\n");
      (* A field that the type leaves open stays unknown. *)
      rejects
        (fin
       ^ {|
h : ℕ → Fin 2 → Two
h zero _ = a
h (suc n) _ = b

z : h _ fzero ≡ b
z = refl
|}
        )
        "unsolved metavariable");
  it "should retry projected occurrences once a later argument fixes the record"
    (fun () ->
      let pair =
        {|
record Pair : Set where
  no-eta-equality
  pattern
  constructor pair
  field
    first : ℕ
    second : ℕ
open Pair
|}
      in
      let retry left right =
        pair ^ "postulate use : {r : Pair} → " ^ left ^ " → r ≡ " ^ right
        ^ " → Bool\nresult : Bool\nresult = use refl refl\n"
      in
      accepts (retry "pair 1 (second r) ≡ r" "pair 1 2");
      accepts (retry "r ≡ pair 1 (second r)" "pair 1 2");
      rejects (retry "pair 1 (second r) ≡ r" "pair 0 2") "!=<";
      rejects (retry "pair 1 (suc (second r)) ≡ r" "pair 1 2") "!=<";
      rejects
        (pair
       ^ "postulate use : {r : Pair} → pair 1 (second r) ≡ r → Bool\n\
          bad : Bool\n\
          bad = use refl\n")
        "unsolved metavariable";
      rejects
        (pair
       ^ "bad : (r : Pair) → pair (first r) (second r) ≡ r\nbad r = refl\n")
        "!=<");
  it "should retry a projection even when the field is applied" (fun () ->
      let use body =
        {|
record Box : Set where
  no-eta-equality
  pattern
  constructor box
  field read : ℕ → ℕ
open Box
postulate use : {r : Box} → box (λ n → |}
        ^ body
        ^ ") ≡ r → r ≡ box suc → Bool\nresult : Bool\nresult = use refl refl\n"
      in
      accepts (use "read r n");
      rejects (use "suc (read r n)") "!=<");
  it "should restrict an inferred function under a map stuck on a variable"
    (fun () ->
      let mapped =
        {|map : (ℕ → ℕ) → List ℕ → List ℕ
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs
h : List ℕ → List ℕ
h [] = []
h (x ∷ xs) = h xs
postulate
  P : List ℕ → Set
  test : {ys : List ℕ} → ((i : ℕ) → P ys) → P (h ys)
  mapped : {f : ℕ → ℕ} → (xs : List ℕ) → P (map f xs)
ok : (xs : List ℕ) → P (h (map suc xs))
|}
      in
      accepts (mapped ^ "ok xs = test (λ i → mapped xs)\n");
      rejects
        (mapped ^ "ok xs = test (λ i → mapped {λ _ → i} xs)\n")
        "unsolved metavariable";
      rejects (mapped ^ "ok xs = test (λ i → mapped {λ _ → 0} xs)\n") "!=<")
