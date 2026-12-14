let describe = Test.describe
let accepts, check, rejects = Source_cases.(accepts, check, rejects)

let () =
  describe "indices" @@ fun it ->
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
|});
  it "should permit reflexive index deletion only at a strict split without K"
    (fun () ->
      let options = "{-# OPTIONS --safe --two-level --without-K #-}\n" in
      let family sort =
        "data Eq (A : Set) (x : A) : A → " ^ sort ^ " where\n"
        ^ "  r : Eq A x x\nelim : {A : Set} {x : A} → Eq A x x → ℕ\n"
        ^ "elim r = 0\n"
      in
      accepts ~options (family "SSet");
      rejects ~options (family "Set") "cannot eliminate the reflexive equation");
  it "should use linear indices while preserving the restriction without K"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      accepts ~options
        {|
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

injective : ∀ {m n} {p q : m ≤ n} → s≤s p ≡ s≤s q → p ≡ q
injective refl = refl
|};
      rejects ~options
        {|
data Indexed : ℕ → Set where
  bind : (index payload : ℕ) → Indexed index

bad : {n x : ℕ} (P : bind n x ≡ bind n x → Set) →
      P refl → (proof : bind n x ≡ bind n x) → P proof
bad P base refl = base
|}
        "cannot eliminate the reflexive equation x = x without K";
      rejects ~options
        {|
data Diagonal : ℕ → ℕ → Set where
  diag : (n : ℕ) → Diagonal n n

bad : {n : ℕ} (P : diag n ≡ diag n → Set) →
      P refl → (proof : diag n ≡ diag n) → P proof
bad P base refl = base
|}
        "cannot eliminate the reflexive equation n = n without K");
  it "should require injectivity evidence even for a nullary constructor"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let loop =
        {|
loop : {A : Set} {x : A} (p : _≡_ {A = x ≡ x} refl refl) → p ≡ refl
loop refl = refl
|}
      in
      rejects ~options loop "cannot apply constructor injectivity without K";
      accepts ~options:"{-# OPTIONS --safe --with-K #-}\n" loop;
      accepts ~options
        {|
loop : (p : _≡_ {A = zero ≡ zero} refl refl) → p ≡ refl
loop refl = refl
|});
  it
    "should discharge an empty eta record while retaining other index equations"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let one = "record One : Set where\n  constructor star\n" in
      accepts ~options
        (one
       ^ {|
data Wrap : Set where
  box : One → Wrap
loop : (p : _≡_ {A = box star ≡ box star} refl refl) → p ≡ refl
loop refl = refl
|}
        );
      rejects ~options
        (one
       ^ {|
data Wrap (A : Set) : Set where
  box : One → A → Wrap A
loop : {A : Set} (x : A) (p : _≡_ {A = box star x ≡ box star x} refl refl) → p ≡ refl
loop x refl = refl
|}
        )
        "cannot apply constructor injectivity without K";
      rejects ~options
        {|
record One (A : Set) : Set where
  constructor star
  field x : A
data Wrap (A : Set) : Set where
  box : One A → Wrap A
loop : {A : Set} (x : A) (p : _≡_ {A = box (star x) ≡ box (star x)} refl refl) → p ≡ refl
loop x refl = refl
|}
        "cannot apply constructor injectivity without K");
  it "should certify empty list indices when a witness occurs twice" (fun () ->
      accepts ~options:"{-# OPTIONS --safe --without-K #-}\n"
        {|
data Empty : List ℕ → Set where
  nil : Empty []
data Both : ∀ {xs ys} → Empty xs → Empty ys → Set where
  pair : Both nil nil
shared : ∀ {xs} {p : Empty xs} → Both p p → Empty xs
shared pair = nil
|});
  it "should check the instantiated index before accepting payload injectivity"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let data = "data D (n : ℕ) : ℕ → Set where\n  c : ℕ → D n n\n" in
      accepts ~options
        (data
       ^ {|
inj : {x y : ℕ} → _≡_ {A = D zero zero} (c x) (c y) → x ≡ y
inj refl = refl
|}
        );
      rejects ~options
        (data
       ^ {|
inj : {n x y : ℕ} → _≡_ {A = D n n} (c x) (c y) → x ≡ y
inj refl = refl
|}
        )
        "cannot apply constructor injectivity without K");
  it "should skip the arguments that an inner constructor's indices fix"
    (fun () ->
      (* [n] occurs in [suc n] and as the hidden argument of [_∷_], which
         the type of [xs] fixes. Pinned Agda 2.8.0 accepts [here-injective]
         and rejects [pair-injective], whose [m] is repeated in plain
         positions. *)
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let vectors =
        {|
data Vec (A : Set) : ℕ → Set where
  []  : Vec A zero
  _∷_ : {n : ℕ} → A → Vec A n → Vec A (suc n)

data Any {A : Set} (P : A → Set) : {n : ℕ} → Vec A n → Set where
  here  : ∀ {n x} {xs : Vec A n} → P x → Any P (x ∷ xs)
  there : ∀ {n x} {xs : Vec A n} → Any P xs → Any P (x ∷ xs)
|}
      in
      accepts ~options
        (vectors
       ^ {|
here-injective : ∀ {A : Set} {P : A → Set} {n x xs} {p q : P x} →
                 here {P = P} {n = n} {xs = xs} p ≡ here q → p ≡ q
here-injective refl = refl
|}
        );
      rejects ~options
        {|
data Pair : ℕ → ℕ → Set where
  pair : (m n : ℕ) → ℕ → Pair (suc m) (suc (m + n))

pair-injective : ∀ {m n a b} → pair m n a ≡ pair m n b → a ≡ b
pair-injective refl = refl
|}
        "cannot eliminate the reflexive equation");
  it "should use the path in a nested index to determine an earlier index"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      accepts ~options
        {|
data At {A : Set} (x : A) : A → Set where
  at : ∀ {y} → x ≡ y → At x y

data Mark {A : Set} {x : A} : (y : A) → At x y → A → Set where
  marked : Mark x (at refl) x

unique : ∀ {A : Set} {x y u v : A} {witness : At x y} →
         Mark y witness u → Mark y witness v → u ≡ v
unique marked marked = refl
|});
  it "should refuse a reflexive path hidden in a nested index" (fun () ->
      rejects ~options:"{-# OPTIONS --safe --without-K #-}\n"
        {|
data At {A : Set} (x : A) : A → Set where
  at : ∀ {y} → y ≡ y → At x y

data Mark {A : Set} {x : A} : (y : A) → At x y → Set where
  marked : Mark x (at refl)

stuck : ∀ {A : Set} {x : A} (P : Mark x (at refl) → Set) →
        P marked → (p : Mark x (at refl)) → P p
stuck P base marked = base
|}
        "cannot eliminate the reflexive equation x = x without K");
  it "should ensure that conflict and cycle rule a case out" (fun () ->
      accepts
        {|
zero≢suc : ∀ {n} → zero ≡ suc n → ⊥
zero≢suc ()
suc≢zero : ∀ {n} → suc n ≡ zero → ⊥
suc≢zero ()
[]≢∷ : ∀ {x : ℕ} {xs} → [] ≡ x ∷ xs → ⊥
[]≢∷ ()
n≢suc-n : ∀ n → n ≡ suc n → ⊥
n≢suc-n n ()
literal : 2 ≡ 3 → ⊥
literal ()
|};
      rejects "f : ∀ n → n ≡ n → ⊥\nf n ()\n" "not absurd";
      rejects "f : zero ≡ zero → ⊥\nf ()\n" "not absurd");
  it "should rule out a cycle only through constructors" (fun () ->
      let pred = "pred : ℕ → ℕ\npred zero = zero\npred (suc m) = m\n" in
      accepts
        (pred
       ^ {|
peeled : ∀ n → suc n ≡ suc (suc n) → ⊥
peeled n ()
mixed : ∀ n (xs : List ℕ) → xs ≡ pred n ∷ xs → ⊥
mixed n xs ()
reduced : ∀ n → n ≡ 1 + n → ⊥
reduced n ()
|}
        );
      (* n = 1 solves this equation, so an absurd pattern would prove ⊥. *)
      rejects
        (pred ^ "never : ∀ n → n ≡ suc (pred n) → ⊥\nnever n ()\n")
        "n occurs in suc (pred n)";
      rejects
        (pred ^ "never : ∀ n → n ≡ suc (suc (pred n)) → ⊥\nnever n ()\n")
        "n occurs in suc (suc (pred n))";
      rejects
        {|
data Tree : Set where
  leaf : Tree
  node : (ℕ → Tree) → Tree

never : ∀ t → t ≡ node (λ _ → t) → ⊥
never t ()
|}
        "t occurs in node (λ _ → t)");
  it "should leave equations through record constructors undecided" (fun () ->
      let box =
        "record Box : Set where\n\
        \  constructor box\n\
        \  field\n\
        \    unbox : ℕ\n\
         open Box\n"
      in
      (* Pinned Agda expands b and finds a cycle. The cycle rule here follows
         only datatype constructors, so it leaves this equation undecided. *)
      rejects
        (box ^ "eta : ∀ b → b ≡ box (suc (unbox b)) → ⊥\neta b ()\n")
        "b occurs in box (suc (b .unbox))";
      rejects
        (box
       ^ {|
predBox : ℕ → Box
predBox zero = box zero
predBox (suc m) = box m
never : ∀ n → n ≡ suc (unbox (predBox n)) → ⊥
never n ()
|}
        )
        "n occurs in suc (predBox n .unbox)";
      (* Eta makes this equation reflexive, so refl applies. *)
      rejects
        (box ^ "same : ∀ b → b ≡ box (unbox b) → ⊥\nsame b ()\n")
        "b occurs in box (b .unbox)");
  it "should use a later equality to decide an absurd record pattern" (fun () ->
      let record =
        {|
record ZeroOnly (n : ℕ) : Set where
  field
    evidence : n ≡ 0
|}
      in
      accepts
        (record
       ^ {|
absurd-first : ∀ {n} → .{{ZeroOnly n}} → n ≡ 1 → ⊥
absurd-first {{()}} refl

equality-first : ∀ {n} → n ≡ 1 → ZeroOnly n → ⊥
equality-first refl ()
|}
        );
      rejects
        (record
       ^ {|
inhabited : ∀ {n} → ZeroOnly n → n ≡ 0 → ⊥
inhabited () refl
|})
        "not absurd";
      (* Agda scope checks the right-hand side of an absurd clause, warns,
         and ignores it. *)
      accepts (record ^ "absurd : ZeroOnly 1 → ℕ\nabsurd () = Set\n");
      rejects
        (record ^ "absurd : ZeroOnly 1 → ℕ\nabsurd () = unknown\n")
        "not in scope: unknown";
      rejects
        (record
       ^ {|
absurd : ZeroOnly 1 → ℕ
absurd ()
  where
    unchecked : ℕ
|})
        "unsupported: an absurd clause with auxiliary declarations");
  it "should retain the guards on eta and dependent record fields" (fun () ->
      rejects
        {|
record NoEta (n : ℕ) : Set where
  no-eta-equality
  field
    evidence : n ≡ 0

bad : ∀ {n} → NoEta n → n ≡ 1 → ⊥
bad () refl
|}
        "not absurd";
      rejects
        {|
record Coinductive (n : ℕ) : Set where
  coinductive
  field
    evidence : n ≡ 0

bad : ∀ {n} → Coinductive n → n ≡ 1 → ⊥
bad () refl
|}
        "pattern matching on coinductive types is not allowed";
      rejects
        {|
record Dependent (n : ℕ) : Set where
  field
    index : ℕ
    evidence : index ≡ n

bad : ∀ {n} → Dependent n → n ≡ 1 → ⊥
bad () refl
|}
        "not absurd");
  it "should find an empty field after inhabited fields in nested eta records"
    (fun () ->
      let nested carrier =
        "record R : Set where\n  field\n    n : ℕ\n    result : " ^ carrier
        ^ "\nrecord Box : Set where\n  field\n    n : ℕ\n    r : R\n"
        ^ "f : Box → ℕ\nf ()\n"
      in
      accepts (nested "⊥");
      rejects (nested "ℕ") "not absurd");
  it "should report a resource limit when the next record needs a deeper split"
    (fun () ->
      let boxes =
        "record End : Set where\nrecord Box (A : Set) : Set where\n"
        ^ "  field get : A\n"
      in
      let rec box n carrier =
        if n = 0 then carrier else "Box (" ^ box (n - 1) carrier ^ ")"
      in
      let nested depth carrier =
        boxes ^ "elim : " ^ box depth carrier ^ " → ⊥\nelim ()\n"
      in
      accepts (nested 31 "⊥");
      accepts (nested 32 "⊥");
      rejects (nested 32 "End") "not absurd";
      (* An omitted branch starts the same search on its argument. *)
      accepts
        (boxes ^ "data D : Set where\n  ok : D\n  bad : " ^ box 32 "⊥"
       ^ " → D\nelim : D → ℕ\nelim ok = 0\n");
      List.iter
        (fun depth ->
          match check (nested depth "⊥") with
          | Error diagnostic ->
              Test.assert_eq ~expected:Check.Resource diagnostic.kind
          | Ok _ -> Test.fail "record emptiness exceeded the depth budget")
        [ 33; 34 ]);
  it "should keep a record field with a stuck equation potentially inhabited"
    (fun () ->
      rejects
        {|
record Box (A : Set) : Set where
  field get : A
bad : (f : ℕ → ℕ) (n m : ℕ) → Box (f n ≡ f m) → ℕ
bad f n m ()
|}
        "not absurd");
  it "should allow an absurd IsOne pattern only on the empty face" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let interval = "open import Agda.Primitive.Cubical\n" in
      accepts ~options (interval ^ "f : IsOne i0 → ℕ\nf ()\n");
      rejects ~options
        (interval ^ "f : IsOne i1 → ℕ\nf ()\n")
        "cannot match on a value of type IsOne i1";
      rejects ~options
        (interval ^ "f : {i : I} → IsOne i → ℕ\nf ()\n")
        "cannot match on a value of type IsOne i:";
      rejects ~options
        (interval ^ "postulate T : I → Set\nf : T i0 → ℕ\nf ()\n")
        "cannot match on a value of type T i0");
  it "should refine a recursive path from a field to a point constructor"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let cone =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
data Cone : Set where
  base : Cone
  contract : (x : Cone) → x ≡p base
copy : Cone → Cone
copy base = base
|}
      in
      accepts ~options (cone ^ "copy (contract x i) = contract (copy x) i\n");
      rejects ~options cone "incomplete pattern matching";
      rejects ~options
        (cone ^ "copy (contract x i) = x\n")
        "x != base at the endpoint i1");
  it "should split a proof field only for a propositional result" (fun () ->
      let options = "{-# OPTIONS --prop #-}\n" in
      let proofs =
        {|
data P : Prop where
  proof : P
data Q : Prop where
  pack : P → Q
|}
      in
      accepts ~options (proofs ^ "unpack : Q → P\nunpack (pack proof) = proof\n");
      rejects ~options
        (proofs ^ "bad : Q → ℕ\nbad (pack proof) = 0\n")
        "cannot split on a datatype in Prop");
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
  it "should infer a witness type after a local call fixes the first field"
    (fun () ->
      let source body =
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; fst; snd)
open import Agda.Builtin.Nat using (Nat; suc)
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
two : {B : Nat → Set} (p q : Σ Nat B) (f : Nat → Nat) (x y : Nat) →
      fst p ≡ f x → f y ≡ fst q → x ≡ x
two p q f x y refl refl = same x
|});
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
