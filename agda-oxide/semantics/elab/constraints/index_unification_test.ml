let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer a hidden argument from the free tail after a copied index"
    (fun () ->
      let source rhs =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat; zero)
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
T : Nat → Set
T n = Σ Nat λ _ → Σ Nat λ _ → Σ Nat λ m → Σ (n ≡ m) λ _ → Nat
same : ∀ {x : Nat} → x ≡ x
same = refl
law : ∀ n → (q : T n) → snd (snd (snd (snd q))) ≡ %s
law n = λ (_ , _ , m , eq , p) → case eq of λ { refl → same }
|}
          rhs
      in
      accepts ~bare:true (source "snd (snd (snd (snd q)))");
      rejects ~bare:true (source "zero") "!=<");
  it "should refine a nested index when the pair depends on the other endpoint"
    (fun () ->
      let source ?(shallow = false) equation rhs =
        let prefix, wildcard =
          if shallow then ("", "") else ("Σ Nat λ _ → ", "_ , ")
        in
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Nat using (Nat; zero)
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
T : Nat → Set
T n = Σ Nat λ _ → %sΣ Nat λ m → Σ (%s) λ _ → m ≡ m
law : ∀ n → T n → n ≡ %s
law n = λ (_ , %sm , eq , p) → case eq of λ { refl → p }
|}
          prefix equation rhs wildcard
      in
      accepts ~bare:true (source ~shallow:true "n ≡ m" "n");
      accepts ~bare:true (source ~shallow:true "m ≡ n" "n");
      rejects ~bare:true (source ~shallow:true "n ≡ m" "zero") "!=<";
      accepts ~bare:true (source "n ≡ m" "n");
      accepts ~bare:true (source "m ≡ n" "n");
      rejects ~bare:true (source "n ≡ m" "zero") "!=<");
  it "should refresh a captured pair after splitting its new index" (fun () ->
      let source constructor =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Nat using (Nat)
record Source : Set where
  no-eta-equality
  pattern
  constructor src
  field val : Nat
record Target (x : Source) : Set where
  no-eta-equality
  pattern
  constructor out
  field val : Nat
data Key : Set where
  tag : Source → Key
  alt : Key
P : Key → Set
P (tag x) = Target x
P alt = Nat
data View : Key → Set where
  seen : (x : Source) → View (tag x)
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
T : Set
T = Σ Key λ k → Σ Key λ _ → P k
law : (p : T) → View (fst p) → Nat
law = λ (k , l , y) v → case v of λ { (seen (src _)) →
  case y of λ (%s n) → n }
|}
          constructor
      in
      accepts ~bare:true (source "out");
      rejects ~bare:true (source "src")
        "a pattern binder needs the constructor of a record with eta");
  it "should infer the surviving tail after matching a nullary head" (fun () ->
      let source rhs =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Sigma using (Σ; fst; snd)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
same : ∀ {n : Nat} → n ≡ n
same = refl
data Key : Set where
  start : Key
T : Set
T = Σ Key λ _ → Nat
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
data View : Key → Set where
  seen : View start
law : (q : T) → View (fst q) → snd q ≡ %s
law q w = case w of λ where
  seen → same
|}
          rhs
      in
      accepts ~bare:true (source "snd q");
      rejects ~bare:true (source "zero") "!=<");
  it "should infer a wrapped unit after splitting a captured pair" (fun () ->
      let source field =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; fst; snd)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
record Box (A : Set) : Set where
  constructor box
  field item : A
data Key : Set where
  start : Key
data Witness : Key → Set where
  base : Witness start
  mark : (n : Key) → n ≡ n → Witness n
T : Set
T = Σ Key λ n → Σ Nat λ _ → Σ Nat λ _ → Σ (Witness n) λ _ → Nat
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
data View : ∀ n → Witness n → Set where
  seen : View start base
  tagged : ∀ n (p : n ≡ n) → View n (mark n p)
out : ∀ {n} → Witness n → Set
out base = Box %s
out (mark _ _) = Nat
law : (p : T) → View (fst p) (fst (snd (snd (snd p)))) →
      out (fst (snd (snd (snd p))))
law p v = case v of λ where
  seen → _
  (tagged n q) → zero
|}
          field
      in
      accepts ~bare:true (source "⊤");
      rejects ~bare:true (source "Nat") "unsolved metavariable");
  it "should match an indexed witness deep in a dependent pair" (fun () ->
      let source ?(goal = "snd (snd (snd (snd p)))") ?(proof = "refl") result =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; fst; snd)
open import Agda.Builtin.Nat using (Nat)
data Key : Set where
  start : Key
data Witness : Key → Set where
  base : Witness start
  mark : (n : Key) → n ≡ n → Witness n
T : Set
T = Σ Nat λ _ → Σ Key λ n → Σ Nat λ _ → Σ (Witness n) λ _ → Nat
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
data View : ∀ n → Witness n → Set where
  seen : View start base
  tagged : ∀ n (p : n ≡ n) → View n (mark n p)
same : ∀ {k : Key} → k ≡ k
same = refl
law : (p : T) → View (fst (snd p)) (fst (snd (snd (snd p)))) →
      %s ≡ %s
law p v = case v of λ where
  seen → refl
  (tagged n q) → %s
|}
          goal result proof
      in
      accepts ~bare:true (source "snd (snd (snd (snd p)))");
      accepts ~bare:true
        (source ~goal:"fst (snd p)" ~proof:"same" "fst (snd p)");
      rejects ~bare:true (source "fst p") "!=<");
  it "should infer congruence endpoints from the surviving pair tails"
    (fun () ->
      accepts ~bare:true
        {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat)
T : Set
T = Σ Nat λ x → Σ Nat λ y → x ≡ y
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
cong : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl
law : (unique : ∀ {a b : Nat} {p q : a ≡ b} → p ≡ q) →
      (x y : T) → fst x ≡ fst y → fst (snd x) ≡ fst (snd y) → x ≡ y
law unique x y p q = case p of λ { refl → case q of λ { refl → cong (λ p → _ , _ , p) unique } }
|});
  it "should refine the next component of two captured pairs" (fun () ->
      let source tail equation =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤)

T : Set
T = Σ Nat λ _ → Σ Nat λ _ → %s

case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x

law : (x y : T) → fst x ≡ fst y → %s → x ≡ y
law x y p q = case p of λ { refl → case q of λ { refl → refl } }
|}
          tail equation
      in
      let forward = "fst (snd x) ≡ fst (snd y)" in
      accepts ~bare:true (source "⊤" forward);
      accepts ~bare:true (source "⊤" "fst (snd y) ≡ fst (snd x)");
      rejects ~bare:true (source "Nat" forward) "!=<";
      rejects ~bare:true (source "⊤" "fst (snd x) ≡ fst (snd x)") "without K");
  it "should refine a nested relation along a map and retain the tag" (fun () ->
      let source ?(options = "") ?(quantity = "") ?(input = "")
          ?(evidence = "_") ?(inner = "") ?(outer = "") ?(target = "Y")
          ?(relation = "pull") ?(tag = "(tag (structure X))") equation =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K %s #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
record Relation (A : Set) : Set₁ where
%s  constructor rel
  field
    hom : A → A → Set
    %stag : Nat

record Space : Set₁ where
%s  constructor space
  field
    carrier : Set
    structure : Relation carrier

open Relation using (hom; tag)
open Space using (carrier; structure)

witness : (%sn : Nat) → n ≡ n
witness n = refl

module _ (X Y : Space) (F : carrier X → carrier %s) where
  pull : carrier X → carrier X → Set
  pull = λ x y → hom (structure %s) (F x) (F y)

  recover : (%s) →
    X ≡ space (carrier X) (rel %s %s)
  recover refl = refl

  observe : (%s) → tag (structure X) ≡ tag (structure X)
  observe refl = witness %s
|}
          options inner quantity outer input target target equation relation tag
          equation evidence
      in
      let forward = "hom (structure X) ≡ pull" in
      accepts ~bare:true (source forward);
      accepts ~bare:true (source "pull ≡ hom (structure X)");
      rejects ~bare:true (source ~tag:"(suc (tag (structure X)))" forward) "!=<";
      rejects ~bare:true (source ~relation:"(λ x y → pull y x)" forward) "!=<";
      let erased = source ~options:"--erasure" ~quantity:"@0 " in
      accepts ~bare:true (erased ~input:"@0 " forward);
      rejects ~bare:true (erased forward) "uses an erased definition";
      rejects ~bare:true
        (erased ~evidence:"(tag (structure X))" forward)
        "declared erased";
      let rigid = "  no-eta-equality\n" in
      let stuck = "cannot decide whether the constructor refl applies" in
      rejects ~bare:true (source ~inner:rigid forward) stuck;
      rejects ~bare:true (source ~outer:rigid forward) stuck;
      rejects ~bare:true (source ~target:"X" forward) stuck);
  it "should refine a nested equality after equating its endpoints" (fun () ->
      let source equation result patterns =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)

record Fiber (f : Nat → Nat) (x : Nat) : Set where
  constructor atPoint
  field
    other : Nat
    path : f x ≡ f other
record Pullback (f : Nat → Nat) : Set where
  constructor pair
  field
    first : Nat
    rest : Fiber f first
open Fiber using (other; path)
open Pullback using (first; rest)

ap : (f : Nat → Nat) {x y : Nat} → x ≡ y → f x ≡ f y
ap f refl = refl

module _ (f : Nat → Nat) (t : Pullback f) where
  rebuild : (p : first t ≡ other (rest t)) →
    %s → %s
  rebuild refl %s = refl

|}
          equation result patterns
      in
      let equation = "ap f p ≡ path (rest t)" in
      let result = "t ≡ pair (first t) (atPoint (first t) refl)" in
      let law =
        {|
law : (f : Nat → Nat) (n : Nat) →
  rebuild f (pair n (atPoint n refl)) refl refl ≡ refl
law f n = refl
|}
      in
      accepts ~bare:true (source equation result "refl" ^ law);
      accepts ~bare:true (source "path (rest t) ≡ ap f p" result "refl" ^ law);
      rejects ~bare:true
        (source equation "first t ≡ suc (first t)" "refl")
        "!=<";
      rejects ~bare:true
        (source (equation ^ " → " ^ equation) result "refl refl")
        "without K");
  it "should require eta in both records before refining a nested proof"
    (fun () ->
      let source inner outer =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)

record Fiber (x : Nat) : Set where
%s  constructor atPoint
  field
    other : Nat
    path : x ≡ x
record Pullback : Set where
%s  constructor pair
  field
    first : Nat
    rest : Fiber first
open Fiber using (other; path)
open Pullback using (first; rest)

rebuild : (t : Pullback) → path (rest t) ≡ refl →
  t ≡ pair (first t) (atPoint (other (rest t)) refl)
rebuild t refl = refl

|}
          inner outer
      in
      let rigid = "  no-eta-equality\n" in
      let blocked = "cannot decide whether the constructor refl applies" in
      accepts ~bare:true (source "" "");
      rejects ~bare:true (source rigid "") blocked;
      rejects ~bare:true (source "" rigid) blocked);
  it "should ensure that solution instantiates a variable" (fun () ->
      accepts
        {|
subst : ∀ (P : ℕ → Set) {m n} → m ≡ n → P m → P n
subst P refl p = p
sym : ∀ {m n : ℕ} → m ≡ n → n ≡ m
sym refl = refl
forced : (m n : ℕ) → m ≡ n → ℕ
forced m .m refl = m
|};
      rejects "forced : (m n : ℕ) → m ≡ n → ℕ\nforced m .(suc m) refl = m\n"
        "dot pattern");
  it "should ensure that a variable bound outside the clause may be determined"
    (fun () ->
      (* A definition is a function of the variables around it as well, so its
     indices may say what they are: a module's parameter, *)
      accepts
        {|
module M (n : ℕ) where
  f : n ≡ zero → ℕ
  f refl = 0
  g : n ≡ zero → n ≡ zero
  g refl = refl
t : M.f zero refl ≡ 0
t = refl
|};
      (* the variables of the clause a local definition stands in, *)
      accepts
        {|
trans′ : {x y z : ℕ} → x ≡ y → y ≡ z → x ≡ z
trans′ {x} {y} {z} x≡y y≡z = helper x≡y
  where
  helper : x ≡ y → x ≡ z
  helper refl = y≡z
|};
      (* and those around a function given by clauses. *)
      accepts
        {|
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
trans′ : {x y z : ℕ} → x ≡ y → y ≡ z → x ≡ z
trans′ x≡y y≡z = case x≡y of λ where refl → y≡z
sym′ : {x y : ℕ} → x ≡ y → y ≡ x
sym′ p = case p of λ { refl → refl }
|});
  it "should ensure that reflexive equations need K" (fun () ->
      let uip = "uip : (x : ℕ) (p : x ≡ x) → p ≡ refl\nuip x refl = refl\n" in
      accepts uip;
      rejects ~options:"{-# OPTIONS --without-K #-}\n" uip "without K";
      rejects ~options:"{-# OPTIONS --cubical-compatible #-}\n" uip "without K";
      accepts ~options:"{-# OPTIONS --with-K #-}\n" uip;
      (* A variable on one side is solved, not deleted, so J is fine. *)
      accepts ~options:"{-# OPTIONS --without-K #-}\n"
        {|
J : {A : Set} {x : A} (P : (y : A) → x ≡ y → Set) → P x refl →
    {y : A} (p : x ≡ y) → P y p
J P base refl = base
|});
  it "should retry a stuck index after solving an independent final index"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source base result =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
f : Nat → Nat
f zero = %s
f (suc n) = suc (f n)
data E : Nat → Nat → Set where
  c : (n : Nat) → E (f n) (suc n)
test : ∀ {m n} → E (suc m) (suc n) → E m n
test {.(f n)} {suc n} (c .(suc n)) = %s
|}
          base result
      in
      accepts ~bare:true ~options (source "zero" "c n");
      rejects ~bare:true ~options (source "suc zero" "c n")
        "incomplete pattern matching";
      rejects ~bare:true ~options (source "zero" "c (suc n)") "!=<");
  it "should use only homogeneous clashes after a blocked type equation"
    (fun () ->
      let family =
        {|
data F (A : Set) (x : A) : (B : Set) → B → ℕ → Set₁ where
  tag : F A x A x zero
data Flag : Set where on : Flag
|}
      in
      rejects
        (family ^ "bad : F Flag on ℕ zero zero → ℕ\nbad ()\n")
        "cannot decide whether the constructor tag applies: Nat ≟ Flag";
      accepts
        (family
       ^ {|
independent : F Flag on ℕ zero (suc zero) → ℕ
independent ()
same : F ℕ zero ℕ (suc zero) zero → ℕ
same ()
|}
        ));
  it "should keep a solved prefix when a later type equation blocks" (fun () ->
      accepts
        {|
postulate A B : Set
data F : (X : Set) → Set → X → Set₁ where
  tag : F ℕ A zero
test : F ℕ B (suc zero) → ℕ
test ()
|});
  it "should find a clash beside a reflexive equation without K" (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      let absurd left right =
        Printf.sprintf
          "record P : Set where\n\
          \  constructor pair\n\
          \  field\n\
          \    fst snd : ℕ\n\
           bad : ∀ n b → pair %s ≡ pair %s → ⊥\n\
           bad n b ()\n"
          left right
      in
      (* The fields are unified in order, and an equation that is stuck
         does not stop the search for a clash. *)
      accepts ~options (absurd "zero b" "(suc n) b");
      accepts ~options (absurd "b zero" "b (suc n)");
      rejects ~options (absurd "b zero" "b zero") "without K");
  it "should delete equal text literals only with K" (fun () ->
      let without_k = "{-# OPTIONS --without-K #-}\n" in
      (* A natural literal is a constructor form: injectivity, not deletion. *)
      accepts ~options:without_k
        "unique : (p : 3 ≡ 3) → p ≡ refl\nunique refl = refl\n";
      let string =
        "open import Agda.Builtin.String\n\
         unique : (p : \"a\" ≡ \"a\") → p ≡ refl\n\
         unique refl = refl\n"
      in
      accepts string;
      rejects ~options:without_k string "without K";
      rejects ~options:without_k
        "open import Agda.Builtin.Char\n\
         unique : (p : 'a' ≡ 'a') → p ≡ refl\n\
         unique refl = refl\n"
        "without K");
  it "should compare a string slice with an equal literal" (fun () ->
      rejects
        {|
open import Agda.Builtin.Char
open import Agda.Builtin.String
open import Agda.Builtin.Maybe
open import Agda.Builtin.Sigma

rest : Maybe (Σ Char (λ _ → String)) → String
rest nothing = ""
rest (just (_ , tail)) = tail

data D : String → Set where
  d : D "bc"

bad : D (rest (primStringUncons "abc")) → ⊥
bad ()
|}
        "not absurd");
  it "should refine eta-expanded function indices without K" (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      accepts ~options
        {|
eta-index : (F G : ℕ → ℕ → Set) →
            (λ x y → F x y) ≡ (λ x y → G x y) → F 0 1 ≡ G 0 1
eta-index F G refl = refl

computed : eta-index (λ _ _ → ℕ) (λ _ _ → ℕ) refl ≡ refl
computed = refl
|};
      rejects ~options
        {|
bad : (F : ℕ → ℕ → Set) →
      (p : (λ x y → F x y) ≡ (λ x y → F x y)) → p ≡ refl
bad F refl = refl
|}
        "without K");
  it "should contract a lambda index only when it applies the binders in order"
    (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      (* Swapped binders are not F itself, so G is solved to the swap. *)
      accepts ~options
        {|
swap : (F G : ℕ → ℕ → Set) →
       (λ x y → F y x) ≡ (λ x y → G x y) → F 1 0 ≡ G 0 1
swap F G refl = refl

repeated : (F G : ℕ → ℕ → Set) →
           (λ x y → F x x) ≡ (λ x y → G x y) → F 1 1 ≡ G 1 0
repeated F G refl = refl
|};
      rejects ~options
        {|
swap : (F G : ℕ → ℕ → Set) →
       (λ x y → F y x) ≡ (λ x y → G x y) → F 0 1 ≡ G 0 1
swap F G refl = refl
|}
        "!=<";
      rejects ~options
        {|
repeated : (F G : ℕ → ℕ → Set) →
           (λ x y → F x x) ≡ (λ x y → G x y) → F 1 0 ≡ G 1 0
repeated F G refl = refl
|}
        "!=<";
      (* A constant argument leaves both sides stuck lambdas. *)
      rejects ~options
        {|
fixed : (F G : ℕ → ℕ → Set) →
        (λ x → F x 0) ≡ (λ x → G x 0) → F 1 0 ≡ G 1 0
fixed F G refl = refl
|}
        "cannot decide whether the constructor refl applies");
  it "should split an eta record containing its own unchanged projection"
    (fun () ->
      let source directive tail first result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
record Pair : Set where
%s  constructor pair
  field
    x : Bool
    y : %s
open Pair
flip : Bool → Bool
flip true = false
flip false = true
align : (r s : Pair) → r ≡ pair (%s) (y s) → %s
align r s refl = refl
|}
          directive tail first result
      in
      let aligned = "y r ≡ y s" in
      let stuck = "cannot decide whether the constructor refl applies" in
      accepts ~bare:true (source "" "Bool" "x r" aligned);
      rejects ~bare:true (source "" "Bool" "x r" "x r ≡ x s") "!=<";
      rejects ~bare:true
        (source "  no-eta-equality\n" "Bool" "x r" aligned)
        stuck;
      rejects ~bare:true (source "  inductive\n" "Pair" "x r" aligned) stuck;
      rejects ~bare:true (source "" "Bool" "flip (x r)" aligned) stuck);
  it "should propagate a previous field refinement through the remaining fields"
    (fun () ->
      accepts ~bare:true
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
record Pair : Set where
  constructor pair
  field
    x : Bool
    y : Bool
open Pair
align : (r s : Pair) → x r ≡ x s → r ≡ s → y r ≡ y s
align r s refl refl = refl
|});
  it "should compare aligned projections with the same section parameters"
    (fun () ->
      let source directive field result =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Equality
record Box (A : Set) : Set where
  field value : A
module Outer (A : Set) ⦃ _ : Box A ⦄ (B : Set) ⦃ _ : Box B ⦄ where
  record Pair : Set where
%s    constructor pair
    field
      x : A
      y : %s
  open Pair
  align : (r s : Pair) → r ≡ pair (x r) (y s) → %s
  align r s refl = refl
|}
          directive field result
      in
      let aligned = "y r ≡ y s" in
      let stuck = "cannot decide whether the constructor refl applies" in
      accepts ~bare:true (source "" "B" aligned);
      rejects ~bare:true (source "" "B" "x r ≡ x s") "!=<";
      rejects ~bare:true
        ("{-# OPTIONS --without-K #-}\n" ^ source "" "B" aligned)
        stuck;
      rejects ~bare:true (source "    inductive\n" "Pair" aligned) stuck;
      rejects ~bare:true (source "    no-eta-equality\n" "B" aligned) stuck)
