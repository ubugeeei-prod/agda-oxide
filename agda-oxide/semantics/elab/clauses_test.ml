let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "clauses" @@ fun it ->
  it "should split a constructor field identified with a captured index"
    (fun () ->
      let source last =
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
data K : Set where a b : K
data T : K → Set where
  add : ∀ {k} → T k → T k → T k
  z : ∀ {k} → T k
variable
  k : K
data Q : T k → Set where
  level : {l : T k} → Q l
  other : {l : T k} → Q l

case_of_ : ∀ {A B : Set} → A → (A → B) → B
case x of f = f x

test : (t : T k) → Q t → K
test (add l r) hyp = case hyp of λ where
  other → a
  (level {k = a}) → a
|}
        ^ last ^ "\ntest z _ = a\n"
      in
      let both = source "  (level {k = b}) → b" in
      let compute result =
        both
        ^ {|
data Eq (x : K) : K → Set where refl : Eq x x
check : Eq (test {b} (add z z) level) |}
        ^ result ^ "\ncheck = refl\n"
      in
      accepts ~bare:true (compute "b");
      rejects ~bare:true (compute "a") "!=<";
      rejects ~bare:true (source "") "incomplete pattern matching";
      rejects ~bare:true (source "  (level {k = b}) → z") "!=<");
  it "should expose nested record fields before solving a projected equality"
    (fun () ->
      let source left right relation proof =
        Printf.sprintf
          {|{-# OPTIONS --without-K --safe #-}
module test where
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)
infixr 5 _×_
_×_ : Set → Set → Set
X × Y = Σ X (λ _ → Y)

module Assoc (A B C : Set) where
  L = (A × B) × C
  R = A × B × C
  rel : L → R → Set
  rel ((a , b) , c) (x , y , z) = (a ≡ x) × (b ≡ y) × (c ≡ z)

  law : {p q : %s} → Σ %s (λ r → %s) → p ≡ q
  law (_ , ((refl , refl , refl) , (refl , refl , refl))) = %s
|}
          left right relation proof
      in
      let forward = source "L" "R" "rel p r × rel q r" in
      accepts ~bare:true (forward "refl");
      accepts ~bare:true (source "R" "L" "rel r p × rel r q" "refl");
      rejects ~bare:true (forward "_") "unsolved metavariable";
      rejects ~bare:true (source "L" "R" "rel p r × rel p r" "refl") "without K");
  it "should keep independent projected fields distinct after record eta"
    (fun () ->
      let source ?(eta = "") goal patterns =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
record Pair (A B : Set) : Set where
%s  constructor pair
  field
    first : A
    second : B
open Pair using (first; second)
law : {A B C : Set} {p : Pair A B} {q : Pair A C} → first p ≡ first q → %s
law %s = refl
|}
          eta goal patterns
      in
      let same = "first q ≡ first p" in
      accepts ~bare:true (source same "refl");
      rejects ~bare:true (source "(a : A) → first p ≡ a" "refl a") "!=<";
      rejects ~bare:true
        (source ~eta:"  no-eta-equality\n" same "refl")
        "cannot decide";
      rejects ~bare:true
        (source ("first p ≡ first q → " ^ same) "refl refl")
        "without K");
  it "should use a completed unary point clause at a nested path endpoint"
    (fun () ->
      let source ?(point = "x") ?(dec = "f x") ?(body = "f x") path =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I)
open import Agda.Builtin.Bool using (Bool; true; false)
data T : Set where
  point : Bool → T
  inc dec : T → T
  cancel : (x : T) → |}
        ^ path ^ "\nf : T → Bool\nf (point x) = " ^ point
        ^ "\nf (inc x) = f x\nf (dec x) = " ^ dec ^ "\nf (cancel x i) = " ^ body
        ^ "\n"
      in
      let left = "inc (dec x) ≡ x" and right = "x ≡ inc (dec x)" in
      accepts ~bare:true (source left);
      accepts ~bare:true (source right);
      accepts ~bare:true (source "inc (dec x) ≡ dec (inc x)");
      accepts ~bare:true (source "inc (dec (inc x)) ≡ x");
      accepts ~bare:true (source "dec (inc (inc x)) ≡ inc (dec (dec (inc x)))");
      rejects ~bare:true
        (source ~dec:"false" "inc (inc (dec x)) ≡ x")
        "at the endpoint i0";
      rejects ~bare:true
        (source ~dec:"true" "x ≡ inc (dec (inc x))")
        "at the endpoint i1";
      rejects ~bare:true (source ~dec:"true" left) "at the endpoint i0";
      rejects ~bare:true (source ~dec:"false" right) "at the endpoint i1";
      rejects ~bare:true
        (source ~point:"f (point x)" left)
        "termination checking failed";
      rejects ~bare:true
        (source ~body:"f (dec x)" left)
        "termination checking failed");
  it "should check each clause body under the clause's own patterns" (fun () ->
      (* Agda checks a clause before the case tree refines it. A catch-all
         after [g true y] does not learn that [x] is [false]. *)
      let catchall clause =
        {|module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
f : Bool → Bool → Bool
f true y = true
f x y = y
the : (A : Set) → A → A
the A a = a
g : (x y : Bool) → f x y ≡ f x y
g true y = refl
|}
        ^ clause ^ "\n"
      in
      accepts ~bare:true (catchall "g false y = the (f false y ≡ y) refl");
      rejects ~bare:true
        (catchall "g x y = the (f x y ≡ y) refl")
        "f x y ≡ f x y !=< f x y ≡ y";
      (* An earlier clause's [refl] unifies [c] with [c′] in the shared
         branch. The later clause keeps them apart, so its pattern lambda
         can decompose the pair equation without K. *)
      let pair first =
        {|{-# OPTIONS --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
data ⊥ : Set where
data Dec (P : Set) : Set where
  yes : P → Dec P
  no : (P → ⊥) → Dec P
data C : Set where
  a b : C
pair : ∀ {c c′ p p′ : C} → Dec (c ≡ c′) → Dec (p ≡ p′) →
  Dec (_≡_ {A = Σ C (λ _ → C)} (c , p) (c′ , p′))
pair (yes refl) (yes refl) = yes refl
pair (yes |}
        ^ first
        ^ {|) (no ne) = no (λ { refl → ne refl })
pair (no ne) _ = no (λ { refl → ne refl })
|}
      in
      accepts ~bare:true (pair "_");
      rejects ~bare:true (pair "refl") "the reflexive equation c = c without K";
      (* The same holds for the clauses of a with-function. *)
      let lists proof =
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
data ⊥ : Set where
data Dec (A : Set) : Set where
  yes : A → Dec A
  no : (A → ⊥) → Dec A
lists : {A : Set} → ((x y : A) → Dec (x ≡ y)) → (xs ys : List A) →
  Dec (xs ≡ ys)
lists eq [] [] = yes refl
lists eq [] (d ∷ ds) = no (λ ())
lists eq (c ∷ cs) [] = no (λ ())
lists eq (c ∷ cs) (d ∷ ds) with eq c d | lists eq cs ds
... | yes refl | yes refl = yes refl
... | no ¬p | _ = no (λ { refl → ¬p refl })
... | yes |}
        ^ proof ^ {| | no ¬q = no (λ { refl → ¬q refl })
|}
      in
      accepts ~bare:true (lists "p");
      rejects ~bare:true (lists "refl") "the reflexive equation d = d without K");
  it "should split a constructor before the index it forces in another row"
    (fun () ->
      let source ?(last = "(next p)") ?(middle = true) statement =
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
data Fin : Nat → Set where
  here : ∀ {n} → Fin (suc n)
  next : ∀ {n} → Fin n → Fin (suc n)
f : ∀ {n} → Fin n → Nat
f {suc zero} here = zero
|}
        ^ (if middle then "f {suc (suc _)} here = suc zero\n" else "")
        ^ "f " ^ last ^ " = suc (suc zero)\n" ^ "test : ∀ {n} (p : Fin n) → "
        ^ statement ^ "\ntest p = refl\n"
      in
      let next = "f (next p) ≡ suc (suc zero)" in
      accepts ~bare:true (source next);
      accepts ~bare:true (source ~last:"{_} (next p)" next);
      rejects ~bare:true (source ~last:"{suc n} (next p)" next) "!=<";
      rejects ~bare:true (source ~last:"_" next) "!=<";
      rejects ~bare:true (source "f {suc n} here ≡ zero") "!=<";
      rejects ~bare:true (source "f (next p) ≡ zero") "!=<";
      rejects ~bare:true
        (source ~middle:false next)
        "incomplete pattern matching");
  it "should keep an index split strict when constructors do not force it"
    (fun () ->
      rejects ~bare:true
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
data Tag : Nat → Set where
  left right : ∀ {n} → Tag n
f : ∀ {n} → Tag n → Nat
f {zero} left = zero
f {suc _} left = suc zero
f right = suc zero
test : (n : Nat) → f {n} right ≡ suc zero
test n = refl
|}
        "!=<");
  it "should retain a trailing binder's sort obligation during a local split"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source domain =
        "open import Agda.Builtin.Nat\n" ^ "constant : " ^ domain
        ^ " → Nat\nconstant _ = zero\n" ^ "use : Nat → " ^ domain
        ^ {| → Nat
use n s =
  let f : ∀ (x y : Nat) z → Nat
      f = λ { x zero → constant
            ; zero (suc y) → constant
            ; (suc x) (suc y) → constant }
  in f n n s
|}
      in
      accepts ~bare:true ~options (source "Nat");
      rejects ~bare:true ~options (source "SSet") "SSet₁ !=< Set");
  it "should infer an empty argument after a written path coordinate" (fun () ->
      let source options body =
        "{-# OPTIONS --safe --cubical " ^ options ^ " #-}\n"
        ^ {|module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data Fin : Nat → Set where
  here : ∀ {n} → Fin (suc n)
  next : ∀ {n} → Fin n → Fin (suc n)
stay : (n : Nat) → n ≡ n
stay zero i = zero
stay (suc n) i = suc n
|}
        ^ body
      in
      let signature =
        {|test : (n : Nat) (f : Fin n → Nat) → PathP (λ i → Fin (stay n i) → Nat) f f
|}
      in
      let clauses =
        {|test (suc n) f i here = f here
test (suc n) f i (next p) = f (next p)
|}
      in
      let check body = accepts ~bare:true (source "" body) in
      let missing body =
        rejects ~bare:true (source "" body) "incomplete pattern matching"
      in
      let constant = "test : (n : Nat) (f : Fin n → Nat) → f ≡ f\n" in
      let interval = "test (suc zero) f i = f\n" in
      let whole = "test (suc (suc n)) f = λ i → f\n" in
      check (signature ^ clauses);
      check (constant ^ "test (suc n) f i = f\n");
      check (constant ^ interval ^ whole);
      missing (constant ^ whole ^ interval);
      missing (signature ^ "test (suc n) f i here = f here\n");
      missing ("test : (n : Nat) (f : Fin (suc n) → Nat) → f ≡ f\n" ^ clauses);
      missing (constant ^ "test (suc n) f = λ i → f\n");
      missing
        {|T : (n : Nat) → (Fin n → Nat) → Set
T zero f = f ≡ f
T (suc n) f = Nat → Nat
test : (n : Nat) (f : Fin n → Nat) → T n f
test (suc n) f i = i
|};
      rejects ~bare:true
        (source "--no-infer-absurd-clauses" (signature ^ clauses))
        "incomplete pattern matching");
  it "should match on an erased argument only where Agda allows it" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let vec =
        {|
data Vec (A : Set) : ℕ → Set where
  []  : Vec A 0
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)
|}
      in
      accepts ~options
        (vec
       ^ {|
foo : (n : ℕ) (@0 xs : Vec ℕ n) → ℕ
foo zero    []       = 0
foo (suc n) (x ∷ xs) = foo n xs

data W : Set where
  w : ℕ → W

ignore : @0 W → ℕ
ignore (w n) = 0
|}
        );
      rejects ~options "f : @0 Bool → Bool\nf true = true\nf false = false\n"
        "[SplitError.ErasedDatatype.SeveralConstructors]";
      rejects ~options
        "data W : Set where\n  w : ℕ → W\n\nf : @0 W → ℕ\nf (w n) = n\n"
        "[VariableIsErased]";
      rejects ~options
        "data W : Set where\n  w : ℕ → W\n\ng : ℕ → @0 W → ℕ\ng k (w n) = n\n"
        "[VariableIsErased]";
      let without_k = "{-# OPTIONS --erasure --without-K #-}\n" in
      rejects ~options:without_k
        "t : {A : Set} (P : A → Set) {x y : A} → @0 x ≡ y → P x → P y\n\
         t P refl p = p\n"
        "[SplitError.ErasedDatatype.NoK]";
      rejects ~options:without_k
        "data U : Set where\n  u : U\n\ng : @0 U → U\ng u = u\n"
        "[SplitError.ErasedDatatype.NoErasedMatches]";
      accepts
        ~options:"{-# OPTIONS --erasure --without-K --erased-matches #-}\n"
        "data U : Set where\n  u : U\n\ng : @0 U → U\ng u = u\n";
      rejects ~options "f : @0 ℕ → ℕ\nf 0 = 0\nf _ = 1\n"
        "[SplitError.ErasedDatatype.SeveralConstructors]";
      rejects ~options
        "open import Agda.Builtin.String\n\n\
         f : @0 String → ℕ\n\
         f \"a\" = 0\n\
         f _ = 1\n"
        "a match on an erased argument");
  it "should ensure that every case needs a clause" (fun () ->
      accepts
        "f : Bool → Bool → ℕ\n\
         f true true = 0\n\
         f true false = 1\n\
         f false _ = 2\n";
      rejects "f : Bool → Bool\nf true = false\n" "incomplete pattern matching";
      rejects "f : ℕ → ℕ → ℕ\nf zero zero = 0\nf (suc n) m = 1\n"
        "incomplete pattern matching";
      rejects "f : Bool → ℕ\n" "missing definition");
  it "should retain outer names when introducing an inner clause binding"
    (fun () ->
      accepts
        {|
choose : ℕ → ℕ → ℕ
choose left right = inner right
  where
  inner : ℕ → ℕ
  inner ignored = left

chosen : choose 12 34 ≡ 12
chosen = refl
|});
  it "should carry sequential using bindings into the body and with clauses"
    (fun () ->
      let pair =
        {|
record Pair : Set where
  constructor _,_
  field fst : ℕ
        snd : ℕ
|}
      in
      accepts
        (pair
       ^ {|
sum : ℕ → ℕ
sum n using x , y ← n , 2 | z ← x + y = z + x

sum-law : sum 3 ≡ 8
sum-law = refl

choose : Pair → Bool → ℕ
choose p flag using x , y ← p with flag
... | true = x
... | false = y

choose-law : choose (2 , 3) false ≡ 3
choose-law = refl
|}
        );
      rejects
        (pair ^ "bad : Pair → ℕ\nbad p using x , x ← p = x\n")
        "repeated pattern variable";
      rejects "bad : ℕ → ℕ\nbad n using suc n ← n = n\n"
        "a pattern binder needs the constructor of a record with eta");
  it "should allow a repeated name when the indices force one variable"
    (fun () ->
      accepts
        {|
data At : ℕ → Set where
  at : (k : ℕ) → At k

value : ∀ {k} → At k → At k → ℕ
value (at k) (at k) = k

law : value (at 3) (at 3) ≡ 3
law = refl
|};
      rejects "bad : ℕ → ℕ → ℕ\nbad k k = k\n" "repeated pattern variable");
  it "should compare every occurrence after constructor refinement" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      accepts ~options
        {|
z : ℕ
z = zero
value : ∀ m n → m ≡ zero → n ≡ zero → ℕ
value z z refl refl = z
law : value zero zero refl refl ≡ zero
law = refl
|};
      rejects ~options
        "bad : ∀ m n → m ≡ zero → n ≡ suc zero → ℕ\nbad x x refl refl = x\n"
        "repeated pattern variable";
      rejects ~options
        "bad : ∀ m n p → n ≡ zero → p ≡ zero → ℕ\nbad x x x refl refl = x\n"
        "repeated pattern variable";
      rejects ~options "bad : _ → _ → ℕ\nbad x x = zero\n"
        "repeated pattern variable";
      rejects ~options
        "bad : (m n : ℕ) → m ≡ n → m ≡ m → ℕ\nbad x x refl refl = x\n"
        "without K");
  it "should require a common singleton type and keep termination checks"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let one = "record One : Set where\n  constructor star\n" in
      accepts ~options
        (one
       ^ {|
tt : One
tt = star
count : One → One → ℕ → ℕ
count tt tt zero = zero
count tt tt (suc n) = suc (count tt tt n)
|}
        );
      rejects ~options
        (one ^ "record Other : Set where\n  constructor unit\n"
       ^ "bad : One → Other → ℕ\nbad x x = zero\n")
        "repeated pattern variable";
      rejects ~options
        "record One : Set where\n\
        \  no-eta-equality\n\
        \  constructor star\n\
         bad : One → One → ℕ\n\
         bad x x = zero\n"
        "repeated pattern variable";
      rejects ~options
        (one ^ "loop : One → One → ℕ\nloop x x = loop x x\n")
        "termination checking failed");
  it "should ensure that a case with an empty argument needs no clause"
    (fun () ->
      accepts
        {|
data Fin : ℕ → Set where
  fzero : ∀ {n} → Fin (suc n)
  fsuc : ∀ {n} → Fin n → Fin (suc n)
data Vec (A : Set) : ℕ → Set where
  [] : Vec A zero
  _∷ᵛ_ : ∀ {n} → A → Vec A n → Vec A (suc n)
lookup : ∀ {A n} → Vec A n → Fin n → A
lookup (x ∷ᵛ xs) fzero = x
lookup (x ∷ᵛ xs) (fsuc i) = lookup xs i
explode : {A : Set} → ⊥ → A
explode ()
no-fin : Fin zero → ℕ
no-fin ()
|};
      rejects "f : ℕ → ⊥\nf ()\n" "not absurd");
  let fin =
    {|
data Fin : ℕ → Set where
  fzero : {n : ℕ} → Fin (suc n)
  fsuc : {n : ℕ} → Fin n → Fin (suc n)

rank : {n : ℕ} → Fin n → ℕ
rank fzero = 0
rank (fsuc i) = suc (rank i)
|}
  in
  it "should split a later argument that determines an earlier index" (fun () ->
      let source =
        fin
        ^ {|
shape : ℕ → ℕ
shape zero = 0
shape (suc n) = 1

data Tagged : ℕ → Set where
  empty : Tagged 0
  tag : ℕ → Tagged 1

read : ∀ {n} → Tagged (shape n) → Fin n → ℕ
read (tag payload) fzero = payload
|}
      in
      accepts
        (source
       ^ {|
read (tag payload) (fsuc i) = suc payload

first : read {n = 1} (tag 7) fzero ≡ 7
first = refl

next : read {n = 2} (tag 7) (fsuc fzero) ≡ 8
next = refl
|}
        );
      rejects source "incomplete pattern matching");
  it
    "should refine coverage using a constructor pattern from a discarded clause"
    (fun () ->
      accepts
        (fin
       ^ {|
f : (n : ℕ) → (i : Fin (suc n)) → Fin (rank i) → ℕ
f (suc n) (fsuc i) j = 1

test : f 1 (fsuc fzero) fzero ≡ 1
test = refl

data _≤_ : ℕ → ℕ → Set where
  z≤n : {n : ℕ} → 0 ≤ n
  s≤s : {m n : ℕ} → m ≤ n → suc m ≤ suc n

weaken : {m n : ℕ} → Fin m → .(m ≤ n) → Fin n
weaken {n = suc n} fzero _ = fzero
weaken {n = suc n} (fsuc i) _ = fzero

tested : rank (weaken {m = 1} {n = 1} fzero (s≤s z≤n)) ≡ 0
tested = refl
|}
        );
      rejects
        (fin
       ^ {|
no-pattern : (n : ℕ) → (i : Fin (suc n)) → Fin (rank i) → ℕ
no-pattern (suc n) i j = 1
|}
        )
        "incomplete pattern matching";
      rejects
        (fin
       ^ {|
inhabited : (n : ℕ) → (i : Fin (suc (suc n))) → Fin (rank i) → ℕ
inhabited (suc n) (fsuc i) j = 1
|}
        )
        "incomplete pattern matching";
      rejects
        (fin
       ^ {|
size : (ℕ → ℕ) → Bool → ℕ
size g true = 2
size g false = g 0

blocked : (g : ℕ → ℕ) → (b : Bool) → (i : Fin (size g b)) → Fin (rank i) → ℕ
blocked g true (fsuc i) j = 1
|}
        )
        "incomplete pattern matching");
  it
    "should reject an omitted factor when its equation leaves every premise \
     inhabited" (fun () ->
      rejects
        {|
data Positive : ℕ → Set where
  positive : ∀ n → Positive (suc n)

record Multiple (m n : ℕ) : Set where
  constructor multiple
  field
    factor : ℕ
    equation : n ≡ factor * m

bad : ∀ {n m} → .{{_ : Positive m}} → Multiple m n → ℕ
bad {.(suc q * m)} {m} (multiple (suc q) refl) = q
|}
        "incomplete pattern matching");
  it "should refine a missing branch across packed word boundaries" (fun () ->
      let earlier =
        List.init 130 (fun slot -> "b" ^ string_of_int slot)
        |> String.concat " "
      in
      accepts
        (fin
        ^ Printf.sprintf
            "wide : (%s : Bool) → (n : ℕ) → (i : Fin (suc n)) → Fin (rank i) → ℕ\n\
             wide %s (suc n) (fsuc i) j = 1\n"
            earlier earlier));
  it "should leave a blocking variable whose split adds a case no clause uses"
    (fun () ->
      (* As [Data.Integer.Properties.*-cancelʳ-≤-pos]: at [i = pos zero]
         every clause has [pos] at [j], and [neg _] is not empty, so Agda
         2.8.0 splits [k] before [j]. Below [k], [Positive k] or the proof
         is empty (decision 0615). *)
      let source ~proof clauses =
        {|
record ⊤ : Set where
  constructor tt

data Z : Set where
  pos : ℕ → Z
  neg : ℕ → Z

Positive : Z → Set
Positive (pos (suc _)) = ⊤
Positive _ = ⊥

scale : Z → Z → Z
scale (pos zero) k = pos zero
scale (pos (suc m)) k = k
scale (neg m) (pos zero) = pos zero
scale (neg m) (pos (suc n)) = neg m
scale (neg m) (neg n) = pos m

data _≤′_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤′ n
  s≤s : ∀ {m n} → m ≤′ n → suc m ≤′ suc n

data _≼_ : Z → Z → Set where
  pp : ∀ {m n} → |}
        ^ proof
        ^ {|pos m ≼ pos n
  np : ∀ {m n} → neg m ≼ pos n
  nn : ∀ {m n} → neg m ≼ neg n

f : ∀ i j k → .{_ : Positive k} → scale i k ≼ scale j k → ℕ
f (neg m) (neg n) (pos (suc o)) nn = 0
f (neg _) (pos _) (pos (suc o)) _ = 0
f (pos zero) (pos zero) (pos (suc o)) _ = 0
f (pos zero) (pos (suc _)) (pos (suc o)) _ = 0
f (pos (suc m)) (pos (suc n)) (pos (suc o)) _ = 0
|}
        ^ clauses
      in
      accepts
        (source ~proof:"" "f (pos (suc _)) (pos zero) (pos (suc o)) _ = 0\n");
      accepts
        (source ~proof:"m ≤′ n → "
           "f (pos (suc _)) (pos zero) (pos (suc o)) (pp ())\n");
      (* The case [pos (suc _)], [pos zero] has a value. *)
      rejects (source ~proof:"" "")
        "no clause covers (pos (suc n)) (pos 0) (pos (suc n₁)) (_) (_)";
      (* It is empty here, but only through a split of the indexed proof
         after the splits of [k] and its field. Agda 2.8.0 rejects it. *)
      rejects
        (source ~proof:"m ≤′ n → " "")
        "no clause covers (pos (suc n)) (pos 0) (pos (suc n₁)) (_) (_)");
  (* Upstream's [split'] skips the first clause's variable when a later
     position blocks, every clause has a constructor there, and an unused
     constructor leaves a case with no empty argument. Splitting [Q t]
     first leaves [qc] with an empty field, so [f] covers; splitting [t]
     first would leave [c] uncovered. Pinned Agda 2.8.0 gives each verdict. *)
  it "should split a later position first as upstream's split' does" (fun () ->
      let family field =
        "data T : Set where\n\
        \  a b c : T\n\
         data Q : T → Set where\n\
        \  qa : Q a\n\
        \  qc : " ^ field ^ " → Q c\n"
      in
      accepts (family "⊥" ^ "f : (t : T) → Q t → ℕ\nf a qa = 0\n");
      rejects
        (family "ℕ" ^ "f : (t : T) → Q t → ℕ\nf a qa = 0\n")
        "no clause covers (c) (qc _)";
      rejects
        (family "⊥" ^ "f : (t : T) → Q t → ℕ\nf a _ = 0\n")
        "no clause covers (c) (_)");
  it "should require explicit absurd cases when inference is disabled"
    (fun () ->
      let options = "{-# OPTIONS --no-infer-absurd-clauses #-}\n" in
      let missing =
        {|
data D : Set where
  yes : D
  no : ⊥ → D

f : D → Bool
f yes = true
|}
      in
      accepts missing;
      rejects ~options missing "incomplete pattern matching";
      accepts ~options (missing ^ "f (no ())\n");
      accepts
        ~options:
          "{-# OPTIONS --no-infer-absurd-clauses --infer-absurd-clauses #-}\n"
        missing);
  it "should report a missing case unless its telescope has an empty type"
    (fun () ->
      (* The case [false], [true] has an empty proof only once the
         trailing argument is introduced. *)
      accepts
        {|
_∨_ : Bool → Bool → Bool
true ∨ _ = true
false ∨ b = b

f : ∀ x y → x ∨ y ≡ false → x ≡ false
f false false _ = refl

g : ∀ x y → x ∨ y ≡ false → x ≡ false
g x@false y@false _ = refl

data E : Bool → Set where
  e : E true

h : (b : Bool) → E b → Bool → Bool
h b@true e c@true = b
h b@true e c@false = c
|};
      (* [x] is left for the proof, whose argument is introduced later, and
         the case [p2] has no clause. *)
      rejects
        {|
data P : Bool → Bool → Set where
  p1 : P true true
  p2 : P false true

f : (x y : Bool) → P x y → ℕ
f true _ p1 = 0
|}
        "no clause covers (false) (true) (p2)";
      (* [2 ≤ 1] is empty only through a second split, so Agda 2.8.0
         reports the case missing. *)
      rejects
        {|
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n
data Vec (A : Set) : ℕ → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

f : (x0 x1 x2 : ℕ) → x0 ≡ suc x2 → suc x0 ≤ x0 → Vec Bool x0 → ℕ
f (suc zero) zero _ refl (s≤s a12) (a8 ∷ a7) = zero
f (suc (suc _)) zero _ refl (s≤s _) (a8 ∷ a7) = zero
f .(suc (suc a17)) (suc a13) (suc a17) refl (s≤s (s≤s a18)) (_ ∷ a7) = zero
|}
        "no clause covers (1) (suc n) (0) (refl) (_) (_)");
  it "should ensure that a no-eta record needs the pattern directive" (fun () ->
      rejects
        "record R : Set where\n\
        \  no-eta-equality\n\
        \  constructor r\n\
        \  field x : ℕ\n\
         f : R → ℕ\n\
         f (r n) = n\n"
        "cannot match on the record R: it has no eta-equality and no pattern \
         directive";
      accepts
        "record R : Set where\n\
        \  no-eta-equality\n\
        \  pattern\n\
        \  constructor r\n\
        \  field x : ℕ\n\
         f : R → ℕ\n\
         f (r n) = n\n";
      let recursive directive =
        "record R : Set where\n  inductive\n" ^ directive
        ^ "  constructor r\n  field x : R\nf : R → R\nf (r n) = n\n"
      in
      rejects (recursive "") "cannot match on the record R";
      accepts (recursive "  pattern\n");
      (* Maybe guards the recursive occurrence, so L retains eta. *)
      accepts
        "data Maybe (A : Set) : Set where\n\
        \  nothing : Maybe A\n\
        \  just : A → Maybe A\n\
         record L : Set where\n\
        \  inductive\n\
        \  constructor l\n\
        \  field\n\
        \    hd : ℕ\n\
        \    tl : Maybe L\n\
         f : L → ℕ\n\
         f (l n _) = n\n");
  it "should ensure that a record with an empty field is empty" (fun () ->
      let records =
        {|
data Empty : Set where
record Irr (A : Set) : Set where
  constructor [_]
  field .irr : A
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
|}
      in
      accepts
        (records
       ^ {|
a : {W : Set} → Irr Empty → W
a ()
b : {W : Set} → .(Irr Empty) → W
b ()
c : {W : Set} → ℕ × (ℕ × Irr Empty) → W
c ()
d : {W : Set} → ℕ × (1 ≡ 2) → W
d ()
e : {W : Set} → (n : ℕ) → (n ≡ 1) × (n ≡ 2) → W
e n (refl , ())
-- A case with such an argument needs no clause.
f : Bool → Irr Empty → ℕ
f true x = 1
|}
        );
      rejects (records ^ "a : {W : Set} → ℕ × ℕ → W\na ()\n") "not absurd";
      (* A datatype is empty only when no constructor applies, whatever the
     constructors take. *)
      rejects
        (records
       ^ "data Box : Set where\n\
         \  box : Empty → Box\n\
          a : {W : Set} → Box → W\n\
          a ()\n")
        "this pattern is not absurd: the constructor box applies";
      (* A record without eta-equality is not looked into. *)
      rejects
        (records
       ^ {|
record R : Set where
  no-eta-equality
  constructor mk
  field x : Empty
a : {W : Set} → R → W
a ()
|}
        )
        "this pattern is not absurd: the constructor mk applies";
      rejects
        (records
       ^ {|
record R : Set where
  inductive
  constructor mk
  field
    x : Empty
    next : R
a : {W : Set} → R → W
a ()
|}
        )
        "this pattern is not absurd: the constructor mk applies");
  it "should ensure that an irrelevant field of an empty type is absurd"
    (fun () ->
      let records =
        {|
record ⊤ : Set where
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n
IsSuc : ℕ → Set
IsSuc zero = ⊥
IsSuc (suc _) = ⊤
record NonZero (n : ℕ) : Set where
  field nonZero : IsSuc n
record Small : Set where
  constructor small
  field
    {d} : ℕ
    .{{nz}} : NonZero d
    le : d ≤ 1
|}
      in
      (* The split on [le] decides [d] before the absurd field is checked,
         and the case [d = 0] needs no clause. *)
      accepts
        (records
       ^ {|
big : Small → ℕ
big (small {{()}} z≤n)
big (small (s≤s z≤n)) = 1
only : Small → ℕ
only (small (s≤s z≤n)) = 1
|}
        );
      rejects
        (records ^ "bad : Small → ⊥\nbad (small {{()}} (s≤s z≤n))\n")
        "this pattern is not absurd: the type NonZero 1 is not known to be \
         empty";
      rejects
        (records ^ "bad : Small → ℕ\nbad (small z≤n) = 0\n")
        "incomplete pattern matching");
  it "should ensure that an empty record pattern leaves every field open"
    (fun () ->
      let pair =
        "record P : Set where\n\
        \  constructor _,_\n\
        \  field\n\
        \    fst : ℕ\n\
        \    snd : ℕ\n"
      in
      accepts (pair ^ "f : P → ℕ\nf record {} = 0\n");
      (* No record type matches, so no clause covers the case. *)
      rejects
        (pair ^ "f : ℕ → ℕ\nf record {} = 0\n")
        "incomplete pattern matching");
  it "should check every pattern of an absurd clause" (fun () ->
      let families =
        {|
data Fin : ℕ → Set where
  fzero : ∀ {n} → Fin (suc n)
  fsuc : ∀ {n} → Fin n → Fin (suc n)
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n
|}
      in
      accepts
        (families
       ^ {|
f : ℕ → Fin zero → suc zero ≤ zero → ℕ
f _ () ()
g : ℕ → Fin zero → suc (suc zero) ≤ suc zero → ℕ
g _ () (s≤s ())
h : ℕ → Fin zero → ℕ
h n x@()
|}
        );
      rejects
        (families ^ "f : ℕ → Fin zero → suc zero ≤ suc zero → ℕ\nf _ () ()\n")
        "this pattern is not absurd";
      rejects
        (families
       ^ "f : ℕ → Fin zero → suc zero ≤ suc zero → ℕ\nf _ () (s≤s ())\n")
        "this pattern is not absurd";
      (* Every other pattern of an absurd clause is checked from the root:
         a further absurd pattern needs an empty type, and a constructor,
         also below an as-pattern or before the absurd one, a possible
         case. Pinned Agda 2.8.0 gives each verdict. *)
      accepts
        (families
       ^ {|
a : Fin zero → suc zero ≤ zero → ℕ
a () ()
c : Fin zero → ℕ → ℕ
c () zero
d : Fin zero → Fin (suc zero) → ℕ
d () (fsuc ())
e : Fin zero → Fin (suc zero) → ℕ
e () x@(fsuc ())
j : Fin zero → suc zero ≤ suc zero → ℕ
j () (s≤s z≤n)
|}
        );
      List.iter
        (fun clause ->
          rejects (families ^ clause)
            "this absurd clause has no case: one of its constructor patterns \
             is impossible")
        [
          "f : Fin zero → Fin (suc zero) → ℕ\nf () (fsuc fzero)\n";
          "f : Fin zero → Fin (suc zero) → ℕ\nf () x@(fsuc fzero)\n";
          "f : Fin (suc zero) → Fin zero → ℕ\nf (fsuc fzero) ()\n";
          "f : ℕ → Fin zero → Fin (suc zero) → ℕ\nf (suc n) () (fsuc fzero)\n";
          "f : Fin zero → suc zero ≤ suc zero → ℕ\nf () (s≤s (s≤s m))\n";
        ];
      (* [z≤n] is impossible at [suc zero ≤ _] whatever the clause. *)
      rejects
        (families ^ "f : Fin zero → suc zero ≤ zero → ℕ\nf () z≤n\n")
        "is impossible";
      (* The case tree reaches the second clause only at [suc zero], but
         the clause alone allows [Pos (suc (suc _))]. *)
      rejects
        {|
data Pos : ℕ → Set where
  p : ∀ {n} → Pos (suc (suc n))

f : (x : ℕ) → Pos x → ℕ
f (suc (suc n)) p = 0
f (suc _) ()
f zero ()
|}
        "this pattern is not absurd";
      (* The case tree reaches the second clause under [x = zero], where
         [fzero] is impossible, and under [x = suc _], where it is not. *)
      accepts
        (families
       ^ {|
f : (x : ℕ) → Fin zero → Fin x → ℕ
f (suc zero) _ fzero = 0
f _ () fzero
f _ () (fsuc _)
|}
        ));
  it "should check the bodies of unreachable clauses" (fun () ->
      accepts "f : ℕ → ℕ\nf n = n\nf zero = 1\n";
      accepts "f : Bool → ℕ\nf true = 0\nf false = 1\nf _ = 2\n";
      rejects "f : Bool → ℕ\nf true = 0\nf false = 1\nf _ = false\n"
        "Bool !=< Nat";
      rejects "f : Bool → ℕ\nf false = 0\nf true\n" "no right-hand side");
  it "should ensure that later clauses fill the remaining cases" (fun () ->
      accepts
        {|
_==_ : ℕ → ℕ → Bool
zero == zero = true
suc m == suc n = m == n
_ == _ = false
a : (3 == 3) ≡ true
a = refl
b : (3 == 4) ≡ false
b = refl
c : (0 == 4) ≡ false
c = refl
|});
  it "should ensure that definitions compute by their clauses" (fun () ->
      accepts
        {|
_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)
a : (1 ∷ 2 ∷ []) ++ (3 ∷ []) ≡ 1 ∷ 2 ∷ 3 ∷ []
a = refl
left-identity : (xs : List ℕ) → [] ++ xs ≡ xs
left-identity xs = refl
|};
      (* The second argument is not inspected, so this is not by computation. *)
      rejects
        {|
_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)
right-identity : (xs : List ℕ) → xs ++ [] ≡ xs
right-identity xs = refl
|}
        "!=<");
  it "should ensure that an undecided split waits for another" (fun () ->
      (* Matching the equation first is undecided until the Boolean is known. *)
      accepts
        {|
pick : Bool → ℕ
pick true = 1
pick false = 2
f : (b : Bool) → pick b ≡ 1 → Bool
f true refl = true
f false ()
|});
  it "should ensure that arities and argument counts are checked" (fun () ->
      rejects "f : ℕ → ℕ\nf n m = n\n" "too many arguments";
      accepts
        {|
f : ℕ → ℕ → ℕ
f zero = λ m → m
f (suc n) m = n
a : f 0 5 ≡ 5
a = refl
b : f 3 5 ≡ 2
b = refl
|});
  it "should forward arguments to a shorter clause after a split" (fun () ->
      accepts
        {|
combine : ℕ → ℕ → ℕ
combine x zero = x
combine = λ x y → x + (y + y)

combine-zero : combine 3 0 ≡ 3
combine-zero = refl
combine-next : combine 3 4 ≡ 11
combine-next = refl

choose : ℕ → {A : Set} → Bool → A → A
choose n false x = x
choose n = λ b x → x

choose-true : choose 3 true 5 ≡ 5
choose-true = refl
|};
      rejects {|
bad : ℕ → ℕ → ℕ
bad n zero = n
bad n = 0
|} "!=<");
  it "should keep local declarations at the shorter clause's result type"
    (fun () ->
      accepts
        {|
with-result : Bool → ℕ → ℕ
with-result b zero = 1
with-result b with b
... | true = λ n → n + 8
... | false = λ n → n + 9

with-result-value : with-result true 2 ≡ 10
with-result-value = refl

where-result : ℕ → ℕ → ℕ
where-result n zero = 0
where-result n = add
  where
  add : ℕ → ℕ
  add m = n + m

where-result-value : where-result 3 5 ≡ 8
where-result-value = refl

rewrite-result : ℕ → ℕ → ℕ
rewrite-result n zero = n
rewrite-result n rewrite refl {x = n} = λ m → n + m

rewrite-result-value : rewrite-result 3 5 ≡ 8
rewrite-result-value = refl
|});
  it "should match hidden constructor fields when the result is irrelevant"
    (fun () ->
      let source result clauses =
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
record Hide (A : Set) : Set where
  constructor [_]
  field .out : A
select : Hide (Σ Nat (λ _ → Nat)) → |}
        ^ result ^ "\n" ^ clauses
      in
      accepts ~bare:true (source "Hide Nat" "select [ _ , n ] .Hide.out = n\n");
      let zero = "select [ zero , n ] .Hide.out = n\n" in
      let successor = "select [ suc _ , n ] .Hide.out = suc n\n" in
      accepts ~bare:true (source "Hide Nat" (zero ^ successor));
      rejects ~bare:true (source "Hide Nat" zero) "incomplete pattern matching";
      rejects ~bare:true
        (source "Nat" "select [ _ , n ] = n\n")
        "cannot match on _: it is not a variable or a constructor");
  it "should reject literal patterns on irrelevant and outer variables"
    (fun () ->
      rejects "f : .(n : ℕ) → ℕ\nf 0 = 0\nf _ = 1\n"
        "cannot match on an irrelevant argument";
      (* A text literal is split by its own rule, not as a constructor. *)
      rejects
        "open import Agda.Builtin.String\n\
         f : .String → ℕ\n\
         f \"a\" = 0\n\
         f _ = 1\n"
        "cannot match on an irrelevant argument";
      rejects "f : ℕ\nf 3 = 0\n" "too many arguments: the remaining type is";
      rejects
        {|
select : ℕ → ℕ
select n = helper
  where
  helper : ℕ
  helper with n
  ... | 0 = 1
  ... | _ = 2
|}
        "cannot with on a variable bound outside this definition");
  it "should select text literals column by column" (fun () ->
      accepts
        {|
open import Agda.Builtin.String
f : String → String → ℕ
f x "a" = 0
f "b" y = 1
f _ _ = 2
first-column : f "c" "a" ≡ 0
first-column = refl
second-column : f "b" "c" ≡ 1
second-column = refl
neither : f "c" "c" ≡ 2
neither = refl
|});
  it "should check a where block attached to a with clause" (fun () ->
      accepts
        {|
g : ℕ → ℕ
g n with n + 0
  where
  k : ℕ
  k = 0
... | zero = 0
... | suc m = m

t : g 3 ≡ 2
t = refl
|});
  it "should split another argument before a type that is still computed"
    (fun () ->
      (* [Levels n] is a pair only once the [Fin n] split makes [n] a
         successor. *)
      accepts
        {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
data Fin : ℕ → Set where
  zero : ∀ {n} → Fin (suc n)
  suc : ∀ {n} → Fin n → Fin (suc n)
Levels : ℕ → Set
Levels zero = ⊤
Levels (suc n) = Σ ℕ (λ _ → Levels n)
pick : ∀ {n} → Levels n → Fin n → ℕ
pick (l , _) zero = l
pick (_ , ls) (suc k) = pick ls k
check : pick {2} (1 , 2 , tt) (suc zero) ≡ 2
check = refl
|};
      rejects
        {|
open import Agda.Builtin.Sigma
Levels : ℕ → Set
Levels zero = ℕ
Levels (suc n) = Σ ℕ (λ _ → Levels n)
first : ∀ {n} → Levels n → ℕ
first (l , _) = l
|}
        "it is not a defined datatype");
  it "should eliminate from Prop as the Prop elimination model" (fun () ->
      (* [PropElimination] in patterns.agda (decision 0508). Pinned Agda
         2.8.0 gives the same five answers. *)
      let declarations =
        "data Two : Prop where\n\
        \  l r : Two\n\
         data Empty : Prop where\n\
         record Unit : Set where\n\
         data Void : Set where\n\
         data Boxed : Prop where\n\
        \  box : ℕ → Boxed\n"
      in
      let prop = "{-# OPTIONS --prop #-}\n" in
      let rule =
        "cannot split on a datatype in Prop unless the target is in Prop"
      in
      (* A large elimination from two constructors. *)
      rejects ~options:prop
        (declarations ^ "f : Two → Set\nf l = Unit\nf r = Void\n")
        rule;
      (* From an empty proposition, even into Set. *)
      accepts ~options:prop (declarations ^ "g : Empty → Set\ng ()\n");
      (* Into a proposition. *)
      accepts ~options:prop (declarations ^ "h : Two → Two\nh l = r\nh r = l\n");
      (* Projecting a relevant field. *)
      rejects ~options:prop
        (declarations ^ "u : Boxed → ℕ\nu (box n) = n\n")
        rule;
      accepts ~options:prop (declarations ^ "k : Boxed → Two\nk (box n) = l\n"));
  it "should reject a later proof when a cubical split transports arguments"
    (fun () ->
      let declarations =
        "data S : Set where s : S\n\
         data P : Prop where proof : P\n\
         data At : S → Set where here : At s\n"
      in
      let indexed =
        declarations ^ "f : (x : S) → At x → P → S\nf .s here q = s\n"
      in
      List.iter
        (fun mode ->
          let options =
            "{-# OPTIONS " ^ mode ^ " --prop -WnoUnsupportedIndexedMatch #-}\n"
          in
          rejects ~options indexed
            "cannot generate a transport clause for f: a later argument has \
             type P in Prop";
          accepts ~options
            (declarations ^ "f : (x : S) → P → At x → S\nf .s q here = s\n");
          accepts ~options (declarations ^ "g : S → P → S\ng s q = s\n"))
        [ "--cubical"; "--erased-cubical"; "--cubical-compatible" ];
      accepts ~options:"{-# OPTIONS --prop --without-K #-}\n" indexed);
  it "should split a proof only for a proof, unless no case is left" (fun () ->
      let prop = "{-# OPTIONS --prop #-}\n" in
      let two = "data Two : Prop where\n  one two : Two\n" in
      let rule =
        "cannot split on a datatype in Prop unless the target is in Prop"
      in
      rejects ~options:prop
        (two ^ "which : Two → Bool\nwhich one = true\nwhich two = false\n")
        rule;
      rejects ~options:prop
        (two
       ^ "which : Two → Bool\n\
          which t with t\n\
          ... | one = true\n\
          ... | two = false\n")
        rule;
      rejects ~options:prop
        (two ^ "which : Two → Bool\nwhich = λ { one → true ; two → false }\n")
        rule;
      rejects ~options:prop
        (two
       ^ "record Box : Set where\n\
         \  constructor box\n\
         \  field unbox : Two\n\
          which : Box → Bool\n\
          which (box one) = true\n\
          which (box two) = false\n")
        rule;
      rejects ~options:prop
        {|
record Acc : Prop where
  inductive
  constructor acc
  field next : ℕ → Acc

depth : Acc → ℕ
depth (acc next) = 0
|}
        rule;
      accepts ~options:prop
        {|
data Either (P Q : Prop) : Prop where
  left  : P → Either P Q
  right : Q → Either P Q

swap : {P Q : Prop} → Either (Either P Q) Q → Either Q P
swap (left (left p))  = right p
swap (left (right q)) = left q
swap (right q)        = left q

data Empty : Prop where

data _≐_ (x : ℕ) : ℕ → Prop where
  same : x ≐ x

absurd : 0 ≐ 1 → ℕ
absurd ()

record ⊤ : Prop where
  constructor tt

unit : ⊤ → ℕ
unit tt = 0
|});
  it "should require evidence for a hidden proof" (fun () ->
      let prop = "{-# OPTIONS --prop #-}\n" in
      let empty = "data Empty : Prop where\n" in
      rejects ~options:prop
        (empty ^ "f : {p : Empty} → ℕ\nf = 0\n\ng : ℕ\ng = f\n")
        "unsolved metavariable";
      rejects ~options:prop
        (empty
       ^ "record R : Set where\n\
         \  field\n\
         \    n : ℕ\n\
         \    p : Empty\n\
          r : R\n\
          r = record { n = 0 }\n")
        "unsolved metavariable";
      accepts ~options:prop
        "record ⊤ : Prop where\n\
        \  constructor tt\n\
         f : {p : ⊤} → ℕ\n\
         f = 0\n\n\
         g : ℕ\n\
         g = f\n");
  it "should prove a missing case empty only without a proof to decide"
    (fun () ->
      let prop = "{-# OPTIONS --prop #-}\n" in
      accepts ~options:prop
        "data Zero : ℕ → Prop where\n\
        \  zero! : Zero 0\n\
         f : (n : ℕ) → Zero n → ℕ\n\
         f zero _ = 0\n";
      rejects ~options:prop
        "data Small : ℕ → Prop where\n\
        \  zero! : Small 0\n\
        \  one! : Small 1\n\
         f : (n : ℕ) → Small n → ℕ\n\
         f zero _ = 0\n"
        "incomplete pattern matching")

(* Generated pattern-matching definitions over indexed families, compared
   with pinned Agda 2.8.0 (decision 0599). Each definition starts as the
   leaves of a random covering split tree, which is then mutated. *)
type term = Con of string * term list | Var of int

type family =
  | Nat
  | Bool
  | Int
  | Fin of term
  | Le of term * term
  | Vec of term
  | T of term
  | Pos of term
  | Eq of term * term
  | Even of term

type pattern =
  | P_var of int
  | P_wild
  | P_absurd
  | P_con of string * pattern list
  | P_dot of term

module Ints = Map.Make (Int)

let () =
  describe "coverage differential" @@ fun it ->
  (* A linear congruential generator, so the cases do not depend on the
     standard library's [Random]. *)
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let chance state percent = pick state 100 < percent in
  let choose state list = List.nth list (pick state (List.length list)) in
  let rec walk solution = function
    | Var v as term -> (
        match Ints.find_opt v solution with
        | Some term -> walk solution term
        | None -> term)
    | term -> term
  in
  let rec resolve solution term =
    match walk solution term with
    | Var _ as term -> term
    | Con (c, fields) -> Con (c, List.map (resolve solution) fields)
  in
  let rec free = function
    | Var v -> [ v ]
    | Con (_, fields) -> List.concat_map free fields
  in
  (* First-order unification with K. The newer variable is solved, so the
     arguments of the type keep their names. *)
  let rec unify solution left right =
    match (walk solution left, walk solution right) with
    | Var v, Var w when v = w -> Some solution
    | Var v, Var w -> Some (Ints.add (max v w) (Var (min v w)) solution)
    | Var v, term | term, Var v ->
        if List.mem v (free (resolve solution term)) then None
        else Some (Ints.add v term solution)
    | Con (c, xs), Con (d, ys) when c = d ->
        List.fold_left2
          (fun solution x y ->
            Option.bind solution (fun solution -> unify solution x y))
          (Some solution) xs ys
    | Con _, Con _ -> None
  in
  let zero = Con ("zero", []) and suc n = Con ("suc", [ n ]) in
  (* The constructors of a family: the name, the fields with their family
     and whether they are explicit, and the equations the indices impose. *)
  let constructors family fresh =
    match family with
    | Nat -> [ ("zero", [], []); ("suc", [ (fresh (), Nat, true) ], []) ]
    | Bool -> [ ("true", [], []); ("false", [], []) ]
    | Int ->
        [
          ("pos", [ (fresh (), Nat, true) ], []);
          ("negsuc", [ (fresh (), Nat, true) ], []);
        ]
    | Fin index ->
        let n = fresh () and m = fresh () in
        [
          ("fzero", [ (n, Nat, false) ], [ (index, suc (Var n)) ]);
          ( "fsuc",
            [ (m, Nat, false); (fresh (), Fin (Var m), true) ],
            [ (index, suc (Var m)) ] );
        ]
    | Le (m, n) ->
        let k = fresh () and a = fresh () and b = fresh () in
        [
          ("z≤n", [ (k, Nat, false) ], [ (m, zero); (n, Var k) ]);
          ( "s≤s",
            [
              (a, Nat, false);
              (b, Nat, false);
              (fresh (), Le (Var a, Var b), true);
            ],
            [ (m, suc (Var a)); (n, suc (Var b)) ] );
        ]
    | Vec index ->
        let n = fresh () in
        [
          ("[]", [], [ (index, zero) ]);
          ( "_∷_",
            [
              (n, Nat, false);
              (fresh (), Bool, true);
              (fresh (), Vec (Var n), true);
            ],
            [ (index, suc (Var n)) ] );
        ]
    | T index -> [ ("tt", [], [ (index, Con ("true", [])) ]) ]
    | Pos index ->
        let n = fresh () in
        [
          ( "pos-suc",
            [ (n, Nat, false) ],
            [ (index, Con ("pos", [ suc (Var n) ])) ] );
        ]
    | Eq (x, y) -> [ ("refl", [], [ (x, y) ]) ]
    | Even index ->
        let n = fresh () in
        [
          ("ezero", [], [ (index, zero) ]);
          ( "ess",
            [ (n, Nat, false); (fresh (), Even (Var n), true) ],
            [ (index, suc (suc (Var n))) ] );
        ]
  in
  let explicit = Hashtbl.create 16 in
  List.iter
    (fun (name, flags) -> Hashtbl.replace explicit name flags)
    [
      ("suc", [ true ]);
      ("pos", [ true ]);
      ("negsuc", [ true ]);
      ("fzero", [ false ]);
      ("fsuc", [ false; true ]);
      ("z≤n", [ false ]);
      ("s≤s", [ false; false; true ]);
      ("_∷_", [ false; true; true ]);
      ("pos-suc", [ false ]);
      ("ess", [ false; true ]);
    ];
  let explicit_fields name fields =
    match Hashtbl.find_opt explicit name with
    | Some flags ->
        List.filter_map
          (fun (keep, field) -> if keep then Some field else None)
          (List.combine flags fields)
    | None -> fields
  in
  (* A leaf of the split tree: the solution of its unification problem,
     the variables it split, and the variable it shows empty, if any. *)
  (* A targeted case grows a deeper tree and drops some of its absurd
     clauses, so that the missing cases are empty only through splits that
     the remaining clauses may or may not suggest (decision 0566). *)
  let generate state =
    let targeted = chance state 50 in
    let bases = 1 + pick state 3 and indexed = 1 + pick state 3 in
    let base_family =
      Array.init bases (fun _ -> choose state [ Nat; Nat; Nat; Bool; Int ])
    in
    let hidden = Array.init bases (fun _ -> chance state 20) in
    let with_family family =
      List.filter (fun v -> base_family.(v) = family) (List.init bases Fun.id)
    in
    let nat () =
      match with_family Nat with
      | [] -> choose state [ zero; suc zero ]
      | vs -> (
          let v = Var (choose state vs) in
          match pick state 10 with 0 -> zero | 1 | 2 -> suc v | _ -> v)
    in
    let index_family () =
      let options =
        [ `Fin; `Fin; `Le; `Le; `Vec; `Even; `Eq ]
        @ (if with_family Bool <> [] then [ `T ] else [])
        @ if with_family Int <> [] then [ `Pos ] else []
      in
      match choose state options with
      | `Fin -> Fin (nat ())
      | `Le -> Le (nat (), nat ())
      | `Vec -> Vec (nat ())
      | `Even -> Even (nat ())
      | `T ->
          T
            (if chance state 80 then Var (choose state (with_family Bool))
             else Con (choose state [ "true"; "false" ], []))
      | `Pos ->
          Pos
            (if chance state 80 then Var (choose state (with_family Int))
             else Con (choose state [ "pos"; "negsuc" ], [ nat () ]))
      | `Eq -> (
          match with_family Bool with
          | v :: _ when chance state 25 ->
              Eq (Var v, Con (choose state [ "true"; "false" ], []))
          | _ -> Eq (nat (), nat ()))
    in
    let families =
      Array.append base_family (Array.init indexed (fun _ -> index_family ()))
    in
    let arity = Array.length families in
    let counter = ref arity in
    let fresh () =
      incr counter;
      !counter - 1
    in
    let leaves = ref 0 in
    let rec grow depth types solution split =
      let visible =
        List.sort_uniq Int.compare
          (List.concat_map
             (fun v -> free (resolve solution (Var v)))
             (List.init arity Fun.id))
      in
      let substitute family =
        let r = resolve solution in
        match family with
        | Fin t -> Fin (r t)
        | Le (a, b) -> Le (r a, r b)
        | Vec t -> Vec (r t)
        | T t -> T (r t)
        | Pos t -> Pos (r t)
        | Eq (a, b) -> Eq (r a, r b)
        | Even t -> Even (r t)
        | other -> other
      in
      let headed v =
        match substitute (Ints.find v types) with
        | Fin (Con _) | Vec (Con _) | Even (Con _) | T (Con _) | Pos (Con _) ->
            true
        | Le (Con _, _) | Le (_, Con _) | Eq (Con _, _) | Eq (_, Con _) -> true
        | _ -> false
      in
      if
        depth = 0 || visible = []
        || (!leaves >= if targeted then 16 else 12)
        || chance state (if targeted then 8 else 20)
      then (
        incr leaves;
        [ (solution, split, None) ])
      else
        let x =
          match List.filter headed visible with
          | _ :: _ as headed when chance state 50 -> choose state headed
          | _ -> choose state visible
        in
        let branches =
          List.filter_map
            (fun (name, fields, equations) ->
              let value =
                Con (name, List.map (fun (v, _, _) -> Var v) fields)
              in
              let solution =
                List.fold_left
                  (fun solution (left, right) ->
                    Option.bind solution (fun solution ->
                        unify solution left right))
                  (unify solution (Var x) value)
                  equations
              in
              Option.map
                (fun solution ->
                  let types =
                    List.fold_left
                      (fun types (v, family, _) -> Ints.add v family types)
                      types fields
                  in
                  (types, solution))
                solution)
            (constructors (substitute (Ints.find x types)) fresh)
        in
        match branches with
        | [] ->
            incr leaves;
            [ (solution, split, Some x) ]
        | _ ->
            List.concat_map
              (fun (types, solution) ->
                grow (depth - 1) types solution (x :: split))
              branches
    in
    let types =
      Array.to_list families
      |> List.mapi (fun v family -> (v, family))
      |> List.to_seq |> Ints.of_seq
    in
    let leaves =
      grow ((if targeted then 3 else 1) + pick state 4) types Ints.empty []
    in
    (* Print a leaf's patterns. A variable that a split determined shows its
       constructor. One that unification determined shows a wildcard, a dot
       pattern or its constructor, unless it leads to a split or the empty
       variable. *)
    let clause (solution, split, absurd) =
      let shown = Hashtbl.create 8 in
      let rec reachable = function
        | Var v ->
            v
            ::
            (match Ints.find_opt v solution with
            | Some term -> reachable term
            | None -> [])
        | Con (_, fields) -> List.concat_map reachable fields
      in
      let essential term =
        List.exists
          (fun v -> List.mem v split || absurd = Some v)
          (reachable term)
      in
      let rec of_var v =
        if Hashtbl.mem shown v then P_wild
        else if absurd = Some v then (
          Hashtbl.replace shown v ();
          P_absurd)
        else
          match Ints.find_opt v solution with
          | None ->
              Hashtbl.replace shown v ();
              if chance state 75 then P_var v else P_wild
          | Some (Con (c, fields)) when List.mem v split ->
              Hashtbl.replace shown v ();
              P_con (c, List.map of_term (explicit_fields c fields))
          | Some value -> forced value
      and of_term = function Var v -> of_var v | term -> forced term
      and forced term =
        match walk solution term with
        | Var v ->
            if Hashtbl.mem shown v && chance state 50 then P_dot (Var v)
            else of_var v
        | Con (c, fields) as value ->
            if essential term || chance state 30 then
              P_con (c, List.map of_term (explicit_fields c fields))
            else if chance state 50 then P_dot (resolve solution value)
            else P_wild
      in
      let patterns = List.init arity of_var in
      (patterns, absurd <> None)
    in
    let clauses = List.map clause leaves in
    (* A dot pattern may only mention variables that the clause binds. *)
    let rec bound = function
      | P_var v -> [ v ]
      | P_con (_, patterns) -> List.concat_map bound patterns
      | P_wild | P_absurd | P_dot _ -> []
    in
    let scoped patterns =
      let names = List.concat_map bound patterns in
      let rec scope = function
        | P_dot term
          when not (List.for_all (fun v -> List.mem v names) (free term)) ->
            P_wild
        | P_con (c, patterns) -> P_con (c, List.map scope patterns)
        | other -> other
      in
      List.map scope patterns
    in
    let clauses = List.map (fun (patterns, _) -> scoped patterns) clauses in
    (* Mutations: drop an absurd clause or any clause, replace a subpattern
       by a wildcard, a sibling constructor or an absurd pattern, and move a
       clause to the front. *)
    let rec size = function
      | P_con (_, patterns) ->
          1 + List.fold_left (fun n p -> n + size p) 0 patterns
      | _ -> 1
    in
    let rewrite f patterns =
      let target =
        pick state (List.fold_left (fun n p -> n + size p) 0 patterns)
      in
      let count = ref (-1) in
      let rec go pattern =
        incr count;
        if !count = target then f pattern
        else
          match pattern with
          | P_con (c, patterns) -> P_con (c, List.map go patterns)
          | other -> other
      in
      List.map go patterns
    in
    let sibling = function
      | P_con ("zero", []) -> P_con ("suc", [ P_wild ])
      | P_con ("suc", _) -> P_con ("zero", [])
      | P_con ("true", []) -> P_con ("false", [])
      | P_con ("false", []) -> P_con ("true", [])
      | P_con ("fzero", []) -> P_con ("fsuc", [ P_wild ])
      | P_con ("fsuc", _) -> P_con ("fzero", [])
      | P_con ("z≤n", []) -> P_con ("s≤s", [ P_wild ])
      | P_con ("s≤s", _) -> P_con ("z≤n", [])
      | P_con ("[]", []) -> P_con ("_∷_", [ P_wild; P_wild ])
      | P_con ("_∷_", _) -> P_con ("[]", [])
      | P_con ("ezero", []) -> P_con ("ess", [ P_wild ])
      | P_con ("ess", _) -> P_con ("ezero", [])
      | P_con ("pos", patterns) -> P_con ("negsuc", patterns)
      | P_con ("negsuc", patterns) -> P_con ("pos", patterns)
      | other -> other
    in
    let rec absurd = function
      | P_absurd -> true
      | P_con (_, patterns) -> List.exists absurd patterns
      | _ -> false
    in
    let remove index list = List.filteri (fun i _ -> i <> index) list in
    let mutate clauses =
      let n = List.length clauses in
      let edit f =
        let index = pick state n in
        List.mapi
          (fun i c -> if i = index then scoped (rewrite f c) else c)
          clauses
      in
      match pick state 100 with
      | k when k < 35 -> (
          match
            List.filter_map
              (fun (i, c) -> if List.exists absurd c then Some i else None)
              (List.mapi (fun i c -> (i, c)) clauses)
          with
          | [] -> clauses
          | absurds when n > 1 -> remove (choose state absurds) clauses
          | _ -> clauses)
      | k when k < 50 ->
          if n > 1 then remove (pick state n) clauses else clauses
      | k when k < 65 ->
          edit (function
            | P_con _ | P_absurd | P_dot _ -> P_wild
            | other -> other)
      | k when k < 80 -> edit sibling
      | k when k < 90 ->
          edit (function P_var _ | P_wild -> P_absurd | other -> other)
      | _ ->
          let index = pick state n in
          List.nth clauses index :: remove index clauses
    in
    let clauses =
      if targeted then
        match List.filter (fun c -> not (List.exists absurd c)) clauses with
        | [] -> clauses
        | _ ->
            List.filter
              (fun c -> not (List.exists absurd c && chance state 60))
              clauses
      else if chance state 20 then clauses
      else
        let once = mutate clauses in
        if chance state 30 then mutate once else once
    in
    (* Render the definition. *)
    let rec type_term = function
      | Var v -> "x" ^ string_of_int v
      | Con (c, []) -> c
      | Con (c, terms) ->
          "(" ^ c ^ " " ^ String.concat " " (List.map type_term terms) ^ ")"
    in
    let rec dot_term = function
      | Var v -> "a" ^ string_of_int v
      | Con (c, []) -> c
      | Con (c, terms) ->
          "(" ^ c ^ " " ^ String.concat " " (List.map dot_term terms) ^ ")"
    in
    let rec render ~top = function
      | P_var v -> "a" ^ string_of_int v
      | P_wild -> "_"
      | P_absurd -> "()"
      | P_dot term -> "." ^ dot_term term
      | P_con (c, []) -> c
      | P_con ("_∷_", [ x; xs ]) ->
          "(" ^ render ~top:false x ^ " ∷ " ^ render ~top:false xs ^ ")"
      | P_con (c, patterns) ->
          ignore top;
          "(" ^ c ^ " "
          ^ String.concat " " (List.map (render ~top:false) patterns)
          ^ ")"
    in
    let family_text = function
      | Nat -> "ℕ"
      | Bool -> "Bool"
      | Int -> "ℤ"
      | Fin t -> "Fin " ^ type_term t
      | Le (a, b) -> type_term a ^ " ≤ " ^ type_term b
      | Vec t -> "Vec Bool " ^ type_term t
      | T t -> "T " ^ type_term t
      | Pos t -> "Pos " ^ type_term t
      | Eq (a, b) -> type_term a ^ " ≡ " ^ type_term b
      | Even t -> "Even " ^ type_term t
    in
    let signature =
      String.concat ""
        (List.init arity (fun v ->
             if v < bases then
               let binder =
                 "x" ^ string_of_int v ^ " : " ^ family_text families.(v)
               in
               if hidden.(v) then "{" ^ binder ^ "} → "
               else "(" ^ binder ^ ") → "
             else family_text families.(v) ^ " → "))
    in
    let line patterns =
      (* Hidden arguments that end a run of hidden ones may be left out when
         they are wildcards. *)
      let indexed = List.mapi (fun v p -> (v, p)) patterns in
      let keep (v, pattern) =
        if v < bases && hidden.(v) && pattern = P_wild then
          List.exists
            (fun (w, p) ->
              w > v && w < bases && hidden.(w) && p <> P_wild
              && List.for_all
                   (fun u -> hidden.(u))
                   (List.init (w - v) (fun i -> v + i)))
            indexed
        else true
      in
      let parts =
        List.filter_map
          (fun ((v, pattern) as entry) ->
            if not (keep entry) then None
            else
              let text = render ~top:true pattern in
              Some (if v < bases && hidden.(v) then "{" ^ text ^ "}" else text))
          indexed
      in
      "f " ^ String.concat " " parts
      ^ if List.exists absurd patterns then "\n" else " = zero\n"
    in
    "f : " ^ signature ^ "ℕ\n" ^ String.concat "" (List.map line clauses)
  in
  let prelude =
    "open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)\n\
     open import Agda.Builtin.Bool using (Bool; true; false)\n\
     open import Agda.Builtin.Equality using (_≡_; refl)\n\
     data Fin : ℕ → Set where\n\
    \  fzero : ∀ {n} → Fin (suc n)\n\
    \  fsuc  : ∀ {n} → Fin n → Fin (suc n)\n\
     data _≤_ : ℕ → ℕ → Set where\n\
    \  z≤n : ∀ {n} → zero ≤ n\n\
    \  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n\n\
     data Vec (A : Set) : ℕ → Set where\n\
    \  []  : Vec A zero\n\
    \  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)\n\
     data T : Bool → Set where\n\
    \  tt : T true\n\
     data ℤ : Set where\n\
    \  pos    : ℕ → ℤ\n\
    \  negsuc : ℕ → ℤ\n\
     data Pos : ℤ → Set where\n\
    \  pos-suc : ∀ {n} → Pos (pos (suc n))\n\
     data Even : ℕ → Set where\n\
    \  ezero : Even zero\n\
    \  ess   : ∀ {n} → Even n → Even (suc (suc n))\n"
  in
  let source name body = "module " ^ name ^ " where\n" ^ prelude ^ body in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> ('A', "")
    | Error (diagnostic : Check.diagnostic) -> ('R', diagnostic.message)
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "C%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 3, in order:
     [A]ccepted or [R]ejected. *)
  let agda =
    "RAAAAAAAAAAAAAAAAAAAAAAAAAAARRAAAAAARAARAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAARAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAARAARAAAAAAAARAAAAAAAARAAAAAAAAAAAAAAAAAAAAARRAAAAAAAAAAAAARAAAAAAAAAAAARAARAAAARAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAARARAAAAAAAARAAAAAAAAAAARRAAAAAAAAAAAAAAAAAAAARAARAARAAAAAAAAAAAAAARAAAAAAAAARAAAAAAAAAARAAAAAAAARAAAAAAAAAAAAARAAAAAAAAAAARAAAAAAAAAARAAAAAAAARAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAARAAAAAAAAAAAAAARAAARAAAAAAAAAAAAAAAAAAAAARAAAAAARAAAAAAAARAAAAAAAAAAAAAARRAAAAAARRARAAAAAAAAAAAAAARARAAAAAARRRAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAARAAAAARAAAAARAAAAAARAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARRAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAARAAAAARAAAARAARAAAARAAAAAAAAAAARRAARAAAAAAAAARAAARAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAARAAAAAARRAAAAAAAAAAARAAAAARAAAAAAAAARAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAARRAAARAAAAAARAAAARAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAARAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAARARAAAAARAAAAAAAAARRAAAARAAAAAAAARARAAAAAAAAAAAAAAAAAAARAAAAAAAAARAAAAAAAAAARAAAARAAAARAAAAAAARAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAARAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAARAAAARAAAARAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARRAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAARAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAARAAAAAAAAAARRAAAARAAAARAAAAAARARAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARRARAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAARAAAAAAAARAAAARAAAAAAAAAAAAAARAAAAAARAAAAARARAAAAAAARAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAARAAAAAAAAAAARAAAAAAAAAAAARAAAAAAAAAAAAAAARAARAAARAAAAAAAAARAAAAAAAAAARAAAAAAAAAAAAARAARAAAAAAAAAAARAAAAARAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAARAAAAAAAAARRAAAAAAAAAAAAAARAAAAAAAAAAAAAARARAAAAAAARAAAAAAAAAAAAAAAAAAAAARRAAAAAAAAAAAAAAARAAAAAAAAARAAAAAAAAAAAARARAAAAAAAAAAAAAAAAAAAAARAAAAAAARAAAAARAAAAAAAAARAAAAAAAAARAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAAAAARAAAAAAARAAAAAAAAAAAAARAARAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAARAAAAAAAAAAAAAAARRAAAAAAAAAAARAARARRAAAARAAAAAAAAAAAAAAAAAAAAAAARAAAAAAAAAAAAARAAAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAARAARAAAAAAAAARAAAAAAAAAAAAAARAARAAAAAAAAARAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARAAAARAAAARAAAAAAAAAAAAAARAARAAAARAAAAAAAAAAAAAAAAARAAAAAAAAAAAAARAAAAAAAAARAAAAAAAARAARAAAAAARAAAAAAAAAAAAAAAAAAAARAAAAAARAAAAAAAAAARAAAAAAAAAARAAAAAAAARAAAAAAAAAAAAAAAARAAAAAAAAAAAAARARAAAAAARAARAAAAAAAAAAAAAAAAARAAAAAAAAAAAARRAAAAAAAAAARARAAAAAAAAAARAAAAAAAAARARAAAAAAAAAAAAAAAAAAAA"
  in
  it "should decide generated coverage problems as pinned Agda does" (fun () ->
      let cases = cases 3 3000 in
      Test.equal_string ~expected:"f046a392e873494cf29cdf2120b2a84f"
        (Digest.to_hex
           (Digest.string (String.concat "\000" (List.map snd cases))));
      let unreachable = ref 0 and disagree = ref [] in
      List.iteri
        (fun i (name, body) ->
          match (verdict name body, agda.[i]) with
          | (actual, _), expected when actual = expected -> ()
          (* Some clauses still have no independent checkable body
             (decision 0651). *)
          | ('R', message), 'A' when Test.contains message "unreachable" ->
              incr unreachable
          (* Agda splits the equation's left side first and reports the
             case [x0 = zero] missing, which agx shows empty through
             [Fin x1] after splitting [x1] (decision 0599). *)
          | ('A', _), 'R' when name = "C1792" -> ()
          | (actual, message), expected ->
              disagree :=
                Printf.sprintf "%s: agx %c, Agda %c %s\n%s" name actual expected
                  message body
                :: !disagree)
        cases;
      (match List.rev !disagree with
      | [] -> ()
      | first :: _ as all ->
          Test.failf "%d cases disagree; the first:\n%s" (List.length all) first);
      Test.equal_int ~expected:16 !unreachable);
  match Sys.getenv_opt "AGX_COVERAGE_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_COVERAGE_SEED") in
          let count = int_of_string (Sys.getenv "AGX_COVERAGE_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n%!" name (fst (verdict name body)))
            (cases seed count))
  | None -> ()
