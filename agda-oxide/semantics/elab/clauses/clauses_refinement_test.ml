let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should keep a dependent field available after splitting its index"
    (fun () ->
      let source result =
        {|data Nat : Set where
  zero : Nat
  suc : Nat → Nat

data Vec : Nat → Set where
  nil : Vec zero
  cons : {n : Nat} → Nat → Vec n → Vec (suc n)

record Packed : Set where
  constructor pack
  field
    size : Nat
    items : Vec size

data Rel : Nat → Nat → Set where
  base : Rel zero zero
  step : {n : Nat} → Rel (suc n) zero

first : (p : Packed) → Rel (Packed.size p) zero → Nat
first p base = zero
first (pack (suc n) (cons x xs)) step = x

data _≡_ (x : Nat) : Nat → Set where
  refl : x ≡ x

law : first (pack (suc zero) (cons (suc zero) nil)) step ≡ |}
        ^ result ^ "\nlaw = refl\n"
      in
      accepts ~bare:true (source "suc zero");
      rejects ~bare:true (source "zero") "!=<");
  it "should try a hidden constructor index that binds a fresh field" (fun () ->
      let source extra =
        {|
open import Agda.Builtin.Nat using (Nat)
data T : Set where
  leaf : Nat → T
  app : T → T → T
data V : T → Set where
  base : ∀ {n} → V (leaf n)
  one : ∀ {n x} → V (app (leaf n) x)
  two : ∀ {n x y} → V (app (app (leaf n) x) y)
data Step : T → Set where
|}
        ^ extra
        ^ {|
  more : ∀ {x y} → Step x → Step (app x y)
data Empty : Set where
normal : ∀ {t} → V t → Step t → Empty
normal base ()
normal two (more (more ()))
|}
      in
      accepts ~bare:true (source "");
      rejects ~bare:true
        (source "  fire : ∀ {n x} → Step (app (leaf n) x)")
        "incomplete pattern matching";
      rejects ~bare:true
        {|
data T : Set where
  leaf : T
  app : T → T → T
data V : T → Set where
  base : V leaf
  one : ∀ {x} → V (app leaf x)
  two : ∀ {x y} → V (app (app leaf x) y)
data Step : T → Set where
  more : ∀ {x y} → Step x → Step (app x y)
data Empty : Set where
normal : ∀ {t} → V t → Step t → Empty
normal base ()
normal two (more (more ()))
|}
        "incomplete pattern matching");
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
      rejects "f : ℕ → ⊥\nf ()\n" "not absurd")
