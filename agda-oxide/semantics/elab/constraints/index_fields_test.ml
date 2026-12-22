let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  Index_cycles_test.register it;
  Index_parameters_test.register it;
  it "should recover the next projected endpoint after a dependent split"
    (fun () ->
      let source goal =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Nat using (Nat)
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
T : Nat → Nat → Set
T a b = Σ Nat λ _ → Σ Nat λ _ → Σ Nat λ _ →
  Σ Nat λ x → Σ Nat λ y → Σ (a ≡ x) λ _ → Σ (b ≡ y) λ _ → x ≡ y
via : ∀ {a b : Nat} → a ≡ b → a ≡ b
via p = p
law : ∀ a b → T a b → %s
law a b = λ (_ , _ , _ , x , y , ax , by , xy) →
  case via ax of λ { refl → case via by of λ { refl → xy } }
|}
          goal
      in
      accepts ~bare:true (source "a ≡ b");
      rejects ~bare:true (source "b ≡ a") "!=<");
  it
    "should contract projected index functions over exactly their fresh \
     arguments" (fun () ->
      let source ?(eta = "") ?(other = "λ x y → op (inner b) x y")
          ?(goal = "p ≡ pair (op (inner b)) (tag p)") arguments =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
record Pair : Set where
%s  constructor pair
  field op : Nat → Nat → Nat
        tag : Nat
record Bundle : Set where
  constructor pack
  field inner : Pair
open Pair using (op; tag)
open Bundle using (inner)
test : (b : Bundle) (p : Pair) →
       (λ x y → op p %s) ≡ (%s) → %s
test b p refl = refl
|}
          eta arguments other goal
      in
      accepts ~bare:true (source "x y");
      let stuck = "cannot decide whether the constructor refl applies" in
      List.iter
        (fun args -> rejects ~bare:true (source args) stuck)
        [ "y x"; "x x" ];
      rejects ~bare:true (source ~eta:"  no-eta-equality\n" "x y") stuck;
      rejects ~bare:true
        (source ~goal:"p ≡ pair (op (inner b)) (suc (tag p))" "x y")
        "!=<";
      rejects ~bare:true
        (source ~other:"op p" ~goal:"p ≡ p" "x y")
        "cannot eliminate the reflexive equation");
  it "should infer the free context after splitting its paired index" (fun () ->
      let source result =
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data C : Nat → Set where
  z : C zero
  s : {n : Nat} → C n → C (suc n)
record Pair (m n : Nat) : Set where
  constructor pair
  field
    left : C m
    right : C n
data OK : {m : Nat} → C m → Set where
  unit : OK z
data Both {m : Nat} (a : C m) : {n : Nat} → C n → Set where
  base : OK a → Both a z
  step : ∀ {n} {y : C n} → OK a → Both a (s y)
valid : ∀ {m n} → Pair m n → Set
valid (pair x y) = Both x y
use : ∀ {m} {x : C m} → OK x → Nat
use unit = zero
test : ∀ {m n} {p : Pair m n} → valid p → Nat
test (base ok) = use ok
test (step ok) = |}
        ^ result ^ "\n"
      in
      accepts ~bare:true (source "use ok");
      rejects ~bare:true (source "use {zero} {z} ok") "!=<");
  it "should refine a nested point without solving its carrier" (fun () ->
      let source ?(inner = "") ?(outer = "") body =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)
record Pointed : Set₁ where
%s  constructor pt
  field Carrier : Set
        point : Carrier
open Pointed using (Carrier; point)
record Bundle : Set₁ where
%s  constructor box
  field base : Pointed
        tag : Carrier base
open Bundle using (base; tag)
%s
|}
          inner outer body
      in
      let equation = "point (base n) ≡ f x" in
      let test premise conclusion =
        Printf.sprintf
          {|test : (n : Bundle) (f : Nat → Carrier (base n)) (x : Nat) →
       %s → %s
test n f x refl = refl|}
          premise conclusion
      in
      let rebuild =
        test equation "n ≡ box (pt (Carrier (base n)) (f x)) (tag n)"
      in
      accepts ~bare:true (source rebuild);
      accepts ~bare:true (source (test "f x ≡ point (base n)" equation));
      rejects ~bare:true (source (test equation "tag n ≡ f x")) "!=<";
      rejects ~bare:true
        (source (test equation "point (base n) ≡ f (suc x)"))
        "!=<";
      let no_eta = "  no-eta-equality\n" in
      let stuck = "cannot decide whether the constructor refl applies" in
      let carrier =
        {|data Sum (A B : Set) : Set where
  left : A → Sum A B
  right : B → Sum A B
test : (p : Bundle) → Carrier (base p) ≡ Sum Nat Nat → Sum Nat Nat
test p refl = tag p|}
      in
      accepts ~bare:true (source carrier);
      rejects ~bare:true (source ~inner:no_eta carrier) stuck;
      rejects ~bare:true (source ~outer:no_eta carrier) stuck;
      rejects ~bare:true (source ~inner:no_eta rebuild) stuck;
      rejects ~bare:true (source ~outer:no_eta rebuild) stuck;
      rejects ~bare:true
        (source
           {|test : (n : Bundle) (f : point (base n) ≡ tag n → Carrier (base n))
          (x : point (base n) ≡ tag n) → point (base n) ≡ f x → point (base n) ≡ f x
test n f x refl = refl|})
        stuck;
      rejects ~bare:true
        (source
           {|test : (n : Bundle) (f : Nat → Carrier (base n)) (x : Nat) →
       point (base n) ≡ f x → point (base n) ≡ f x → point (base n) ≡ f x
test n f x refl refl = refl|})
        "without K");
  it "should refine an eta field from two projections of another slot"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(eta = "") ?(proof = "refl") equation conclusion =
        {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
record Pair : Set where
|}
        ^ eta
        ^ {|  constructor pair
  field left right : Nat
open Pair using (left; right)
record Bundle : Set where
  constructor pack
  field inner : Pair
open Bundle using (inner)
test : (s : Bundle) (p : Pair) → |}
        ^ equation ^ " → " ^ conclusion ^ "\ntest s p " ^ proof ^ " = refl\n"
      in
      let forward = "left p ≡ right (inner s)" in
      let backward = "right (inner s) ≡ left p" in
      let accept source = accepts ~bare:true ~options source in
      let reject source = rejects ~bare:true ~options source in
      accept (source forward backward);
      accept (source backward forward);
      accept (source forward "p ≡ pair (right (inner s)) (right p)");
      reject (source forward "left p ≡ left (inner s)") "!=<";
      reject (source forward "p ≡ pair (right (inner s)) (left p)") "!=<";
      reject
        (source ~eta:"  no-eta-equality\n" forward backward)
        "cannot decide whether the constructor refl applies";
      reject
        (source ~proof:"refl refl" (forward ^ " → " ^ forward) backward)
        "cannot eliminate the reflexive equation");
  it "should refine the first flexible variable through a single projection"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source result =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record Box : Set where
  constructor box
  field get : Nat
choose : Nat → Box
choose zero = box zero
choose (suc n) = box n

test : (x n : Nat) → choose n ≡ box x → Box.get (choose n) ≡ |}
        ^ result ^ {|
test x n refl = refl
|}
      in
      accepts ~bare:true ~options (source "x");
      rejects ~bare:true ~options (source "n") "!=<");

  it "should solve an eta record index by projecting a stuck computation"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(eta = "") equation field =
        {|open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Pair : Set where
|}
        ^ eta
        ^ {|  constructor pair
  field fst snd : Nat
choose : Nat → Pair
choose zero = pair zero zero
choose (suc n) = pair n n
test : (n x y : Nat) → |}
        ^ equation ^ " → Pair.fst (choose n) ≡ " ^ field
        ^ "\ntest n x y refl = refl\n"
      in
      let forward = "choose n ≡ pair x y" in
      accepts ~bare:true ~options (source forward "x");
      accepts ~bare:true ~options (source "pair x y ≡ choose n" "x");
      rejects ~bare:true ~options (source forward "y") "!=<";
      let stuck text =
        rejects ~bare:true ~options text
          "cannot decide whether the constructor refl applies"
      in
      stuck (source ~eta:"  no-eta-equality\n" forward "x");
      stuck (source "choose n ≡ pair x x" "x");
      stuck (source "choose n ≡ pair n y" "x"));
  it "should infer the index of a partially applied dependent pair family"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let family =
        {|
open import Agda.Builtin.Sigma
F : ℕ → Set → Set
F zero A = Σ A (λ _ → A)
F (suc n) A = (x y : A) → F n (x ≡ y)
T : ℕ → Set₁
T n = Σ Set (F n)
carrier : {n : ℕ} → T n → Set
carrier = fst
extract : {n : ℕ} (p : T n) → F n (carrier p)
extract = snd

|}
      in
      accepts ~options
        (family
       ^ {|
get : (n : ℕ) → T n → Set
get n p = carrier p
use : (n : ℕ) (p : T (suc n)) → (x y : fst p) → F n (x ≡ y)
use n p x y = extract p x y
|}
        );
      rejects ~options
        (family ^ {|
bad : (p : T zero) → F 1 (fst p)
bad p = extract p
|})
        "!=<";
      rejects ~options
        (family ^ {|
bad : (n : ℕ) (p : T n) → carrier p ≡ ℕ
bad n p = refl
|})
        "!=<";
      rejects ~options
        (family ^ {|
bad : Set
bad = carrier _
|})
        "unsolved metavariable");
  it "should bound inversion under a family missing two arguments" (fun () ->
      let source =
        {|
open import Agda.Builtin.Sigma
F : ℕ → Set → Set → Set
F zero A B = Σ A (λ _ → B)
F (suc n) A B = (x y : A) → F n (x ≡ y) B
data K (g : Set → Set → Set) : Set₁ where
  box : K g
get : {n : ℕ} → K (F n) → ℕ
get {n} p = n
use : (n : ℕ) (p : K (F n)) → ℕ
use n p = get p
|}
      in
      rejects
        ~options:"{-# OPTIONS --safe --without-K --inversion-max-depth=1 #-}\n"
        source "unsolved metavariable";
      accepts
        ~options:"{-# OPTIONS --safe --without-K --inversion-max-depth=2 #-}\n"
        source);
  it "should bound argument problems independently of nested inversions"
    (fun () ->
      let shallow =
        "{-# OPTIONS --safe --without-K --inversion-max-depth=1 #-}\n"
      in
      let deeper =
        "{-# OPTIONS --safe --without-K --inversion-max-depth=2 #-}\n"
      in
      let full =
        {|
F : ℕ → Set
F zero = ℕ
F (suc n) = F n → ℕ
data K (g : Set) : Set₁ where
  box : K g
get : {n : ℕ} → K (F n) → ℕ
get {n} p = n
use : (n : ℕ) (p : K (F n)) → ℕ
use n p = get p
|}
      in
      rejects ~options:shallow full "unsolved metavariable";
      accepts ~options:deeper full;
      accepts ~options:deeper
        {|
open import Agda.Builtin.Sigma
F : ℕ → Set → Set
F zero A = Σ A (λ _ → A)
F (suc n) A = (x y : A) → F n (x ≡ y)
T : ℕ → Set₁
T n = Σ Set (F n)
carrier : {n : ℕ} → T n → Set
carrier = fst
get : (n : ℕ) → T (suc n) → Set
get n p = carrier p
|});
  it "should recover only fresh fields forced by a run-time constructor pattern"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      accepts ~options
        {|
next : ℕ → ℕ
next = suc
data D : ℕ → Set where
  c : (@0 n : ℕ) → D (next n)
pred : (n : ℕ) → D n → ℕ
pred .(suc m) (c m) = m
computed : pred 3 (c 2) ≡ 2
computed = refl
|};
      rejects ~options
        {|
postulate f : ℕ → ℕ
data D : ℕ → Set where
  c : (@0 n : ℕ) → D (f n)
bad : (n : ℕ) → D n → ℕ
bad n (c m) = n
|}
        "cannot use f n₁ as a run-time solution for n";
      rejects ~options
        "bad : (@0 n : ℕ) (m : ℕ) → suc n ≡ m → ℕ\nbad n m refl = m\n"
        "cannot use suc n as a run-time solution for m");
  it "should recover an earlier erased field from a nested list index"
    (fun () ->
      accepts ~options:"{-# OPTIONS --erasure #-}\n"
        {|
data D : List ℕ → Set where
  c : (@0 n : ℕ) (m k : ℕ) → D (m ∷ k ∷ n ∷ [])
pick : (xs : List ℕ) → D xs → ℕ
pick .(m ∷ k ∷ n ∷ []) (c n m k) = n
computed : pick (3 ∷ 4 ∷ 2 ∷ []) (c 2 3 4) ≡ 2
computed = refl
|});
  it "should recover only the run-time component of a parameterized index"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let pair =
        {|
data Pair (A B : Set) : Set where
  pair : @0 A → B → Pair A B
data D : Pair ℕ ℕ → Set where
  c : (@0 n m : ℕ) → D (pair n m)
pick : (p : Pair ℕ ℕ) → D p → ℕ
|}
      in
      accepts ~options
        (pair
       ^ {|
pick p (c n m) = m
computed : pick (pair 2 3) (c 2 3) ≡ 3
computed = refl
|}
        );
      rejects ~options
        (pair ^ "pick p (c n m) = n\n")
        "Variable n is declared erased");
  it "should recover just the run-time fields of a record index" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let pick ?(eta = "") ?(first = "@0 ") ?(quantity = "") field =
        Printf.sprintf
          {|
record Pair (A B : Set) : Set where
%s  constructor pair
  field
    %sfirst : A
    second : B
data D : Pair ℕ ℕ → Set where
  c : (@0 n m : ℕ) → D (pair n m)
pick : (%sp : Pair ℕ ℕ) → D p → ℕ
pick p (c n m) = %s
|}
          eta first quantity field
      in
      let result =
        "computed : pick (pair 2 3) (c 2 3) ≡ 3\ncomputed = refl\n"
      in
      accepts ~options (pick "m" ^ result);
      accepts ~options (pick ~eta:"  no-eta-equality\n" "m" ^ result);
      rejects ~options (pick "n") "Variable n is declared erased";
      rejects ~options (pick ~first:"." "n") "Variable n is declared erased";
      rejects ~options (pick ~quantity:"@0 " "m")
        "Variable m is declared erased");
  it "should keep a forced field erased when its index is erased" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let pick quantity =
        "data D : ℕ → Set where\n  c : (@0 n : ℕ) → D (suc n)\npick : ("
        ^ quantity ^ "x : ℕ) → D x → ℕ\npick x (c n) = n\n"
      in
      accepts ~options (pick "");
      rejects ~options (pick "@0 ") "Variable n is declared erased");
  it "should distinguish dependent and independent clashes inside a record"
    (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      let record =
        {|
record Tagged : Set₁ where
  constructor tag
  field
    A : Set
    x : A
    n : ℕ
|}
      in
      accepts ~options (record ^ "ok : tag ℕ 0 0 ≡ tag ℕ 1 1 → ⊥\nok ()\n");
      rejects ~options
        (record ^ "bad : tag ℕ 0 0 ≡ tag ℕ 1 0 → ⊥\nbad ()\n")
        "cannot eliminate the reflexive equation Nat = Nat without K");
  it "should solve only variables at the equation type under size subtyping"
    (fun () ->
      let options = "{-# OPTIONS --sized-types #-}\n" in
      let data = "open import Agda.Builtin.Size\ndata D : Size → Set where\n" in
      accepts ~options
        (data
       ^ {|
widen : ∀ {s} {i : Size< s} (x : D s) (y : D i) → _≡_ {A = D s} x y → ℕ
widen x y refl = 0
other : ∀ {s} {i : Size< s} (x : D i) (y : D s) → _≡_ {A = D s} x y → ℕ
other x y refl = 0
|}
        );
      rejects ~options
        (data
       ^ {|
bad : ∀ {s} {i j : Size< s} (x : D i) (y : D j) → _≡_ {A = D s} x y → ℕ
bad x y refl = 0
|}
        )
        "cannot decide whether the constructor refl applies: y ≟ x");
  it "should preserve erasure when a split solves a run-time variable"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      accepts ~options
        {|
postulate tag : @0 ℕ → ℕ
ok : (@0 n : ℕ) (m : ℕ) → tag n ≡ m → ℕ
ok n m refl = m
keep : (@0 n : ℕ) (m : ℕ) → n ≡ m → ℕ
keep n m refl = m
opposite : (@0 n : ℕ) (m : ℕ) → m ≡ n → ℕ
opposite n m refl = m
@0 erased : (@0 n : ℕ) (m : ℕ) → n + 0 ≡ m → ℕ
erased n m refl = m
|};
      rejects ~options
        "bad : (@0 n : ℕ) (m : ℕ) → n + 0 ≡ m → ℕ\nbad n m refl = m\n"
        "cannot use n + 0 as a run-time solution for m");
  it "should keep erased lambda binders until their uses are checked" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let family quantity =
        "test : (f : " ^ quantity ^ "ℕ → ℕ) (g : @0 ℕ → ℕ)"
        ^ {|
       → @0 _≡_ {A = @0 ℕ → ℕ} g (λ (@0 x) → f x)
       → @0 ℕ → ℕ
test f g refl = g
|}
      in
      accepts ~options (family "@0 ");
      rejects ~options (family "")
        "cannot use λ x → f x as a run-time solution for g");
  it "should reject cyclic dependencies through the types of index variables"
    (fun () ->
      let family =
        {|
data Family (A : Set) (M : A → Set) : Set → Set where
  pack : (x : A) → Family A M (M x)
|}
      in
      accepts
        (family
       ^ {|
good : (A B : Set) (M : A → Set) → Family A M B → A
good A .(M x) M (pack x) = x
|}
        );
      rejects
        (family
       ^ {|
bad : (A : Set) (M : A → Set) → Family A M A → A
bad .(M x) M (pack x) = x
|}
        )
        "M x depends on A through a variable type");
  it "should compare partial constructor indices as functions" (fun () ->
      let family =
        {|
data N : Set where
  z : N
  s : N → N
  plus : N → N → N
data D : (N → N) → Set where
  c : D s
  d : (x : N) → D (plus x)
  e : D (λ x → s x)
|}
      in
      rejects
        (family ^ "f : D s → N\nf c = z\nf e = s z\n")
        "cannot decide whether the constructor d applies";
      accepts (family ^ "p : s ≡ (λ x → s x)\np = refl\n");
      rejects
        (family ^ "no : plus z ≡ plus (s z) → ⊥\nno ()\n")
        "cannot decide whether the constructor refl applies");
  it "should ensure that injectivity peels equal constructors" (fun () ->
      accepts
        {|
suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-injective refl = refl
∷-injective : ∀ {x y : ℕ} {xs ys} → x ∷ xs ≡ y ∷ ys → xs ≡ ys
∷-injective refl = refl
deep : ∀ {m n} → suc (suc m) ≡ suc (suc n) → m ≡ n
deep refl = refl
|});
  it "should invert linear eta record indices beneath a list constructor"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let pair =
        "record Pair : Set where\n  constructor pair\n  field fst snd : ℕ\n"
      in
      let family index =
        "data D : List Pair → Set where\n  wrap : (x y z : ℕ) → D (" ^ index
        ^ " ∷ [])\n"
      in
      let linear = family "pair x y" in
      let injective =
        "inj : ∀ x y u v → wrap x y u ≡ wrap x y v → u ≡ v\n\
         inj x y u v refl = refl\n"
      in
      accepts ~options (pair ^ linear ^ injective);
      accepts ~options (pair ^ family "pair y x" ^ injective);
      rejects ~options (pair ^ family "pair x x" ^ injective) "without K";
      rejects ~options
        (pair ^ linear
       ^ "bad : ∀ x y z (p : wrap x y z ≡ wrap x y z) → p ≡ refl\n\
          bad x y z refl = refl\n")
        "cannot eliminate the reflexive equation z = z without K";
      rejects ~options
        ("record Pair : Set where\n\
         \  constructor pair\n\
         \  field\n\
         \    .fst : ℕ\n\
         \    snd : ℕ\n" ^ linear ^ injective)
        "without K");
  it "should omit only irrelevant fields from constructor equations" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let data = "data R : Set where\n  mk : ℕ → .ℕ → R\n" in
      accepts ~options
        (data
       ^ {|
inj : {x y a b : ℕ} → mk x a ≡ mk y b → x ≡ y
inj refl = refl
|});
      rejects ~options
        (data
       ^ {|
bad : {x y a b : ℕ} → mk x a ≡ mk y b → a ≡ b
bad refl = refl
|})
        "a ≡ a !=< a ≡ b";
      rejects ~options
        (data
       ^ {|
bad : {x a b : ℕ} → (p : mk x a ≡ mk x b) → p ≡ refl
bad refl = refl
|}
        )
        "cannot eliminate the reflexive equation x = x without K");
  it "should keep the index and payload positions across an irrelevant field"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let data = {|
data R : ℕ → Set where
  mk : (n x : ℕ) → .ℕ → R n
|} in
      accepts ~options
        (data
       ^ {|
inj : {n x y a b : ℕ} → mk n x a ≡ mk n y b → x ≡ y
inj refl = refl
|}
        );
      rejects ~options
        (data
       ^ {|
bad : {n x a b : ℕ} (e : mk n x a ≡ mk n x b) → e ≡ refl
bad refl = refl
|}
        )
        "cannot eliminate the reflexive equation x = x without K");
  it "should keep constructor witnesses unavailable to relevant code" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let data = "data R : Set where\n  mk : ℕ → .ℕ → R\nbad : R → ℕ\n" in
      rejects ~options
        (data ^ "bad (mk x a) = a\n")
        "a is irrelevant, so it cannot be used in a relevant position";
      rejects ~options
        (data ^ "bad (mk x zero) = zero\nbad (mk x (suc a)) = zero\n")
        "cannot match on");
  it "should infer irrelevant witnesses from a constructor pattern" (fun () ->
      accepts ~options:"{-# OPTIONS --safe --without-K #-}\n"
        {|
record R : Set where
  no-eta-equality
  pattern
  constructor mk
  field
    n : ℕ
    .p : ℕ

cong : ∀ {x y} .{a b : ℕ} → x ≡ y → mk x a ≡ mk y b
cong refl = refl

test : (r s : R) → R.n r ≡ R.n s → r ≡ s
test (mk x _) (mk y _) = cong
|})
