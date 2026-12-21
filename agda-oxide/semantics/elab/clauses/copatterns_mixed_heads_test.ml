let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  let options = Copatterns_sources_test.safe in
  it "should keep a record argument in its field after a disjoint whole clause"
    (fun () ->
      let prefix =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
Pair = Σ Nat (λ _ → Nat)
family : Nat → Set
family zero = Nat
family (suc _) = Pair

f : (n : Nat) → Nat → Pair → family n
f zero k p = k
fst (f (suc n) k (x , p)) = x
|}
      in
      let complete =
        prefix
        ^ {|
snd (f (suc n) k p) = snd p
law : (k x y : Nat) → f (suc zero) k (x , y) ≡ (x , y)
law k x y = refl
|}
      in
      accepts ~bare:true ~options complete;
      rejects ~bare:true ~options prefix "no clause defines the field snd";
      rejects ~bare:true ~options (prefix ^ "snd (f (suc n) k p) = p\n") "!=<");
  it "should check the first pair in each branch before its dependent law"
    (fun () ->
      let prefix =
        {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
ap : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f refl = refl
data T : Set where
  root step : Nat → T
P = Σ Nat (λ _ → Nat)
law : (m : Nat) (v : T) → Σ P (λ x → x ≡ x)
fst (fst (law m (root n))) = zero
snd (fst (law m (root n))) = m
snd (law m (root n)) = refl
|}
      in
      let pair = "fst (law m (step n)) = suc n , suc m\n" in
      let law value =
        "snd (law m (step n)) = ap (λ y → suc n , " ^ value ^ ") refl\n"
      in
      accepts ~bare:true ~options (prefix ^ pair ^ law "suc y");
      rejects ~bare:true ~options (prefix ^ pair ^ law "suc (suc y)") "!=<";
      rejects ~bare:true ~options
        (prefix ^ law "suc y" ^ pair)
        "unsolved metavariable");
  it "should keep a parenthesized variable in its projection clause" (fun () ->
      let source =
        {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
pack : Nat → Nat → Σ Nat (λ _ → Nat)
fst (pack zero b) = zero
snd (pack zero (b)) = b
pack (suc n) b = n , b
check : pack zero 2 ≡ (zero , 2)
check = refl
|}
      in
      accepts ~bare:true ~options source;
      rejects ~bare:true ~options
        (source ^ "bad : pack zero 2 ≡ (zero , 1)\nbad = refl\n")
        "!=<");
  it "should split a dependent pair before checking a nested path field"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source first second =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primINeg; primIMax)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
isContr : Set → Set
isContr A = Σ A (λ a → (b : A) → a ≡ b)
P : Nat → Set
P n = Σ (⊤ → Nat) (λ f → f tt ≡ n)
law : (n : Nat) → isContr (P n)
fst (law zero) = (λ _ → zero) , (λ _ → zero)
snd (law zero) (f , p) i = (λ _ → p (primINeg i)) , (λ j → p (primIMax (primINeg i) j))
fst (law (suc n)) = (λ _ → suc n) , (λ _ → suc n)
fst (snd (law (suc n)) f i) x = |}
        ^ first ^ "\n" ^ second
      in
      let at = "snd f (primINeg i)" in
      let second =
        "snd (snd (law (suc n)) f i) j = snd f (primIMax (primINeg i) j)\n"
      in
      accepts ~options ~bare:true (source at second);
      rejects ~options ~bare:true (source "snd f i" second) "at the endpoint";
      rejects ~options ~bare:true (source at "")
        "no clause defines the field snd");
  it "should align a named implicit before splitting a trailing field argument"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source first second =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
record R : Set where
  constructor mk
  field
    f : Bool → Nat
    g : Nat
open R using (f; g)
test : {A : Nat} → Nat → Nat → R
|}
        ^ first ^ "\n" ^ second
        ^ {|
g (test {A = a} zero n) = a
test (suc m) n = mk (λ _ → n) m
|}
      in
      let first = "f (test zero n) false = n" in
      let second = "f (test {A = a} zero n) true = a" in
      accepts ~bare:true ~options (source first second);
      accepts ~bare:true ~options
        (source "f (test {A = a} zero n) false = a" "f (test zero n) true = n");
      rejects ~bare:true ~options (source first "")
        "incomplete pattern matching";
      rejects ~bare:true ~options
        (source "f (test zero n) false = a" second)
        "not in scope: a");
  it "should expose the centre of a named branch at the path endpoints"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source endpoint =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primINeg; primIMax)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
isContr : Set → Set
isContr A = Σ A (λ a → (b : A) → a ≡ b)
P : Nat → Set
P n = Σ (⊤ → Nat) (λ f → f tt ≡ n)
law : {G H : Nat} → (n : Nat) → isContr (P n)
fst (law {G = G} {H = H} zero) = (λ _ → zero) , (λ _ → zero)
snd (law {G = G} {H = H} zero) (f , p) i = (λ _ → p (primINeg i)) , (λ j → p (primIMax (primINeg i) j))
fst (law {G = G} {H = H} (suc n)) = (λ _ → suc n) , (λ _ → suc n)
fst (snd (law {G = G} {H = H} (suc n)) f i) x = |}
        ^ endpoint
        ^ {|
snd (snd (law (suc n)) f i) j = snd f (primIMax (primINeg i) j)
|}
      in
      accepts ~bare:true ~options (source "snd f (primINeg i)");
      rejects ~bare:true ~options (source "snd f i") "at the endpoint");
  it "should align several named implicits across nested projections" (fun () ->
      let source first second =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
Pair : Set
Pair = Σ Nat (λ _ → Nat)
test : {A B : Nat} → Nat → Σ Nat (λ _ → Nat → Pair)
fst (test {A = a} {B = b} zero) = a
snd (test {A = a} {B = b} zero) m = b , m
|}
        ^ first ^ "\n" ^ second ^ "\n"
      in
      let first =
        {|fst (test {A = a} {B = b} (suc n)) = a
fst (snd (test {A = a} {B = b} (suc n)) m) = b|}
      in
      let last rhs = "snd (snd (test (suc n)) m) = " ^ rhs in
      accepts ~bare:true ~options (source first (last "n"));
      accepts ~bare:true ~options
        (source first "snd (snd (test {A = a} (suc n)) m) = a");
      accepts ~bare:true ~options
        (source {|fst (test (suc n)) = n
fst (snd (test (suc n)) m) = m|}
           "snd (snd (test {A = a} {B = b} (suc n)) m) = a");
      let rejects_name name =
        rejects ~bare:true ~options
          (source first (last name))
          "no clause defines the field snd"
      in
      rejects_name "a";
      rejects_name "b";
      rejects ~bare:true ~options (source first "")
        "no clause defines the field snd");
  let mixed_record endpoint f g law =
    {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
record R : Set where
  constructor mk
  field
    f : Nat → Nat
    g : Nat → Nat
    law : (n : Nat) → |}
    ^ endpoint
    ^ {|
open R
test : Nat → R
test zero = mk (λ n → n) (λ n → n) (λ n i → n)
f (test (suc m)) n = |}
    ^ f ^ "\ng (test (suc m)) n = " ^ g ^ "\nlaw (test (suc m)) n i = " ^ law
    ^ "\n"
  in
  it "should recheck mixed copattern laws through sibling projections"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source f = mixed_record "f (g n) ≡ n" f "n" in
      let proof = "f (test (suc m)) (g (test (suc m)) n)" in
      accepts ~bare:true ~options (source "n" proof);
      accepts ~bare:true ~options
        (source "n" "test (suc m) .f (test (suc m) .g n)");
      rejects ~bare:true ~options (source "suc n" proof) "unsolved constraint";
      rejects ~bare:true ~options
        (source "f (test (suc m)) n" proof)
        "termination checking failed for test";
      rejects ~bare:true ~options
        (source "n" "f (test (suc m)) (suc n)")
        "unsolved constraint";
      rejects ~bare:true ~options
        (source "n" "f (test (suc m)) (law (test (suc m)) n i)")
        "termination checking failed for test");
  it "should check a sibling after trailing arguments in a mixed path branch"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source f law =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
record R : Set where
  constructor mk
  field
    f : Nat
    law : f ≡ f
open R
test : (m n : Nat) → mk n (λ _ → n) ≡ mk n (λ _ → n)
test zero n j = mk n (λ _ → n)
test (suc m) n j .f = |}
        ^ f ^ "\ntest (suc m) n j .law i = " ^ law ^ "\n"
      in
      let first = "test (suc m) n j .f" in
      accepts ~bare:true ~options (source "n" first);
      accepts ~bare:true ~options (source "n" "f (test (suc m) n j)");
      rejects ~bare:true ~options
        (source "n" ("suc (" ^ first ^ ")"))
        "at the endpoint i0";
      rejects ~bare:true ~options (source first first)
        "termination checking failed for test";
      rejects ~bare:true ~options
        (source "n" "test (suc m) n j .law i")
        "termination checking failed for test");
  it "should retain the recursive edge when a sibling computes by induction"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source argument =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
record R : Set where
  constructor mk
  field
    f : Nat
    law : f ≡ f
open R
test : Nat → Nat → R
test zero n = mk n (λ _ → n)
test (suc m) n .f = suc (test |}
        ^ argument ^ {| n .f)
test (suc m) n .law i = test (suc m) n .f
|}
      in
      accepts ~bare:true ~options (source "m");
      rejects ~bare:true ~options (source "(suc m)")
        "termination checking failed for test");
  it "should distinguish a sibling projection from a mixed field cycle"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source f g = mixed_record "n ≡ n" f g "n" in
      let first = "f (test (suc m)) n" and second = "g (test (suc m)) n" in
      accepts ~bare:true ~options (source second "n");
      accepts ~bare:true ~options (source "n" first);
      rejects ~bare:true ~options
        (source "g (test (suc (f (test (suc m)) n))) n" "m")
        "termination checking failed for test";
      rejects ~bare:true ~options
        (source "test (suc (test (suc m) .f n)) .g n" "m")
        "termination checking failed for test";
      rejects ~bare:true ~options (source first "n")
        "termination checking failed for test";
      rejects ~bare:true ~options (source second first)
        "termination checking failed for test");
  it "should check nested fields in a constructor branch" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source field result =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record R : Set where
  constructor r
  field left right : Nat
record S : Set where
  constructor s
  field top : R
        next : Nat
open R
open S
pair : Nat → S
pair zero = s (r zero zero) zero
left (top (pair (suc n))) = n
|}
        ^ field ^ {|
next (pair (suc n)) = n
proof : pair 2 ≡ s (r |} ^ result
        ^ ") 1\nproof = refl\n"
      in
      let right = "right (top (pair (suc n))) = suc n" in
      accepts ~bare:true ~options (source right "1 2");
      rejects ~bare:true ~options (source right "2 1") "!=<";
      rejects ~bare:true ~options (source "" "1 2")
        "no clause defines the field right";
      rejects ~bare:true ~options
        (source "next (top (pair (suc n))) = suc n" "1 2")
        "next is not a field of the record type R");
  let interleaved =
    {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record R : Set where
  constructor mk
  field f g : Nat
test : Nat → Nat → R
test zero m = mk m zero
R.f (test (suc n) zero) = n
|}
  in
  it "should collect interleaved fields across disjoint constructor branches"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let partial =
        interleaved
        ^ {|
R.f (test (suc n) (suc m)) = m
R.g (test (suc n) zero) = suc n
|}
      in
      let complete = partial ^ "R.g (test (suc n) (suc m)) = n\n" in
      let laws =
        {|
left : test 3 0 ≡ mk 2 3
left = refl
right : test 3 2 ≡ mk 1 2
right = refl
|}
      in
      accepts ~bare:true ~options (complete ^ laws);
      rejects ~bare:true ~options partial "no clause defines the field g";
      (* Agda warns about the duplicate, checks its body and keeps the first. *)
      let duplicate body =
        complete ^ "R.g (test (suc n) zero) = " ^ body ^ "\n"
      in
      accepts ~bare:true ~options (duplicate "n" ^ laws);
      rejects ~bare:true ~options (duplicate "Set") "Set₁ !=< Nat");
  it "should keep overlapping clauses and distinct pattern binders apart"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let blocked clauses =
        rejects ~bare:true ~options (interleaved ^ clauses)
          "incomplete pattern matching"
      in
      blocked {|
test (suc n) m = mk n m
R.g (test (suc n) zero) = suc n
|};
      (* The earlier catchall gives g the value zero at (3, 0). *)
      blocked
        {|
R.g (test (suc n) m) = m
R.g (test (suc n) zero) = suc n
R.f (test (suc n) (suc m)) = m
R.g (test (suc n) (suc m)) = n
wrong : test 3 0 ≡ mk 2 3
wrong = refl
|};
      (* The binder n of the first clause is not in scope under k. *)
      blocked
        {|
R.f (test (suc n) (suc m)) = m
R.g (test (suc k) zero) = suc n
R.g (test (suc n) (suc m)) = n
|});
  it "should share a written implicit pattern without capturing another field"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source ?(outer = "") first second =
        {|
open import Agda.Builtin.Nat
record R (A : Set) : Set where
  constructor mk
  field f g : A → A
|}
        ^ outer
        ^ {|
test : {A : Set} → Nat → R A
test zero = mk (λ x → x) (λ x → x)
R.f (test |}
        ^ first ^ "\nR.g (test " ^ second ^ "\n"
      in
      let plain = "(suc n)) = λ x → x" in
      let named = "{A = A} (suc n)) = λ (x : A) → x" in
      let unbound = "(suc n)) = λ (x : A) → x" in
      accepts ~bare:true ~options (source plain named);
      accepts ~bare:true ~options (source named plain);
      accepts ~bare:true ~options
        (source plain "{A = B} (suc n)) = λ (x : B) → x");
      rejects ~bare:true ~options
        (source plain "{B = A} (suc n)) = λ (x : A) → x")
        "unexpected hidden argument pattern";
      rejects ~bare:true ~options (source unbound named) "not in scope: A";
      let local = {|(suc n)) = ident
  where
  ident : A → A
  ident x = x|} in
      rejects ~bare:true ~options (source local named) "not in scope: A";
      rejects ~bare:true ~options (source named local)
        "no clause defines the field g";
      rejects ~bare:true ~options
        (source ~outer:"A : Set\nA = Nat\n" unbound named)
        "Nat !=< A";
      rejects ~bare:true ~options
        (source plain "{A = A} (suc n)) = λ (x : A) → zero")
        "Nat !=< A");
  it "should project fields written as operands of a clause-head operator"
    (fun () ->
      let source result clause =
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
record Inner : Set where
  field value : Nat
record Outer : Set where
  field poset : Inner
open Outer using (poset)
_! : |}
        ^ result ^ "\n" ^ clause ^ "\n"
      in
      accepts ~bare:true
        (source "Outer"
           {|(.poset !) .Inner.value = zero
proof : Inner.value (poset _!) ≡ zero
proof = refl|});
      rejects ~bare:true
        (source "Outer" "(.Inner.value !) .Inner.value = zero")
        "value is not a field of the record type Outer";
      rejects ~bare:true
        (source "Nat → Outer" "(.poset !) .Inner.value = zero")
        "after its 1 explicit arguments";
      accepts ~bare:true
        (source "(n : Nat) → n ≡ zero → Nat" "(.zero !) refl = zero");
      accepts ~bare:true
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
record R : Set where
  field value : Nat → Nat
open R using (value)
!_ : R
! .value = λ x → x
_$_ : Nat → R
x $ .value = λ _ → x
_#_ : R
.value # x = x
prefix : value !_ 5 ≡ 5
prefix = refl
infix-left : value (_$_ 3) 5 ≡ 3
infix-left = refl
infix-right : value _#_ 5 ≡ 5
infix-right = refl
|});
  it "should check a mixed prefix dot pattern after the field argument"
    (fun () ->
      let options =
        "{-# OPTIONS --safe --without-K --no-postfix-projections #-}\n"
      in
      (* Reduced from agda-unimath's truncated-types. Only the run clause
         can use refl to refine y. Its sibling still sees independent inputs. *)
      let branch run =
        {|
record R (x y : ℕ) : Set where
  constructor pack
  field
    key : ℕ
    run : x ≡ y → ℕ
open R

T : Bool → ℕ → ℕ → Set
T true x y = R x y
T false x y = ℕ

f : (b : Bool) (x y : ℕ) → T b x y
key (f true x y) = y
|}
        ^ run ^ "f false x y = x\n"
      in
      accepts ~options
        (branch "run (f true x .x) refl = suc x\n"
        ^ {|
first : key (f true 3 4) ≡ 4
first = refl

extra : run (f true 2 2) refl ≡ 3
extra = refl

ordinary : f false 5 6 ≡ 5
ordinary = refl
|}
        );
      rejects ~options
        (branch "run (f true x .0) refl = suc x\n")
        "this dot pattern";
      rejects ~options
        (branch "run (f true x .x) p = suc x\n")
        "this dot pattern";
      rejects ~options (branch "run (f true x .x) refl = y\n") "not in scope: y";
      rejects ~options (branch "run (f true x .x) refl = false\n") "!=<";
      rejects ~options (branch "") "no clause defines the field run");
  it "should keep mixed projection binders distinct and reject overlapping rows"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let record =
        {|
record R : Set where
  constructor pack
  field
    key : ℕ
    run : ℕ → ℕ
open R
|}
      in
      rejects ~options
        (record
       ^ {|
f : ℕ → Bool → ℕ → R
key (f x true y) = x
run (f x true y) x = x
f x false y = pack y suc
|}
        )
        "a shadowed variable";
      rejects ~options
        (record
       ^ {|
f : ℕ → ℕ → R
key (f (suc x) y) = x
run (f (suc x) y) (suc x) = x
run (f (suc x) y) zero = 0
f zero y = pack y suc
|}
        )
        "a shadowed variable";
      rejects ~options
        (record
       ^ {|
data Flag : ℕ → Set where
  yes no : Flag zero
x : ℕ
x = 0

f : (n : ℕ) → Flag n → ℕ → R
key (f .x yes x) = x
run (f .x yes y) n = n
f .x no y = pack y suc
|}
        )
        "a shadowed variable";
      rejects ~options
        (record
       ^ {|
f : Bool → ℕ → R
key (f true x) = x
run (f true y) n = n
f b y = pack y suc
|}
        )
        "no clause defines the field run");
  it "should check each mixed projection's where block in its own scope"
    (fun () ->
      let source ?(first = "m = n") ?(second = "n") ?(recursive = "f n")
          ?(result = "3") () =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

record Pair (A B : Set) : Set where
  constructor pair
  field left : A
        right : B
open Pair using (left; right)

f : Nat → Pair Nat (Pair Nat Nat)
left (f (suc n)) = m
  where
  %s
left (right (f (suc n))) = %s
right (right (f (suc n))) = suc (right (right m))
  where
  m = %s
f zero with zero
... | _ = pair 0 (pair 0 0)

ok : f 3 ≡ pair 2 (pair 2 %s)
ok = refl
|}
          first second recursive result
      in
      accepts ~bare:true (source ());
      rejects ~bare:true (source ~result:"4" ()) "!=<";
      rejects ~bare:true (source ~second:"m" ()) "not in scope: m";
      rejects ~bare:true
        (source ~first:"m = n\n  n = 1" ())
        "duplicate definition of n";
      rejects ~bare:true
        (source ~first:"m = n\n  z : Nat\n  z = Pair" ())
        "!=< Nat";
      rejects ~bare:true (source ~recursive:"n" ()) "Nat !=< Pair";
      rejects ~bare:true
        (source ~recursive:"f (suc n)" ())
        "termination checking failed");
  it "should preserve qualified fields when grouping mixed clauses" (fun () ->
      let source rhs =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Pair : Set where
  constructor pair
  field a b : Nat
fill : {n : Nat} → Pair
Pair.a (fill {n = zero}) = 0
Pair.b (fill {n = zero}) = |}
        ^ rhs
        ^ {|
fill {n = suc n} = pair n n
ok : fill {zero} ≡ pair 0 1
ok = refl
|}
      in
      accepts ~bare:true ~options (source "1");
      rejects ~bare:true ~options (source "2") "!=<")
