let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "auxiliary" @@ fun it ->
  it "should let a with-bound value select its constructor in the clause"
    (fun () ->
      let source target fields rhs =
        {|
module test where
data B : Set where
  yes : B
data A : Set where
  defn : B → A
data C : Set where
  defn : B → B → C
data R : Set where
  refl : A → R
data S : Set where
  refl : C → S
f : B → |}
        ^ target ^ "\nf x with refl (defn " ^ fields ^ ")\n... | eq = " ^ rhs
        ^ "\n"
      in
      accepts ~bare:true (source "S" "x x" "eq");
      accepts ~bare:true (source "R" "x" "eq");
      rejects ~bare:true (source "R" "x x" "eq") "A is not a function type";
      rejects ~bare:true (source "S" "x (A.defn x)" "eq") "A !=< B";
      rejects ~bare:true (source "B" "x x" "yes") "unsolved metavariable");
  it "should retain hidden arguments of a function scrutinee" (fun () ->
      let source =
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
id : {A : Set} → A → A
id x = x
select : Bool → Nat → Nat
select true n = n
select false n = suc n
use : Nat
use with id
... | f = select (f true) (f zero)
value : use ≡ zero
value = refl
merge : Nat → Maybe Nat
merge n = just n
verify : (n : Nat) → {z : Nat} → merge n ≡ just z → Nat
verify _ = λ { refl → zero }
check : Nat → Nat
check n with merge n | verify n
... | just z | proof = proof refl
|}
      in
      accepts ~bare:true (source ^ "... | nothing | proof = zero\n");
      rejects ~bare:true source "incomplete pattern matching");
  it "should infer a hidden argument of a data-valued scrutinee" (fun () ->
      accepts ~bare:true
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
record Marker : Set where
  constructor mark
scrutinee : {marker : Marker} → Bool
scrutinee = true
test : Bool
test with scrutinee
... | true = true
... | false = false
check : test ≡ true
check = refl
|});
  it "should settle hidden indices before abstracting a dependent scrutinee"
    (fun () ->
      let source branch =
        {|
open import Agda.Builtin.Nat
data Unit : Set where
  unit : Unit
D : Nat → Set
D zero = Unit
D (suc n) = Nat
Cover : Nat → Set
Cover zero = Unit
Cover (suc n) = Nat
module _ (up : {m n : Nat} → D m → D (m + n))
         (split : {n : Nat} (m : Nat) → D (m + n) → Nat)
         (hyp : {n : Nat} (m : Nat) (i : D m) → Cover (split {n} m (up i))) where
  law : {n : Nat} (m : Nat) (i : D m) → Cover (split {n} m (up i))
  law {n} m i with split {n} m (up i) | hyp {n} m i
  ... | zero | unit = |}
        ^ branch ^ "\n  ... | suc k | x = x\n"
      in
      accepts ~bare:true (source "unit");
      rejects ~bare:true (source "zero") "Nat !=< Unit");
  let lemmas =
    {|
+-zero : ∀ n → n + 0 ≡ n
+-zero zero = refl
+-zero (suc n) rewrite +-zero n = refl
+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n rewrite +-suc m n = refl
|}
  in

  let a_with_clause_may_refine_the_parent's_patterns () =
    accepts
      {|
pred? : (n : ℕ) → Bool → ℕ
pred? n b with b
pred? zero b | true = 0
pred? (suc n) b | true = n
pred? n b | false = n
a : pred? 5 true ≡ 4
a = refl
|}
  in
  it "should check rewrite and with equations at a fixed small universe"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let relation =
        {|
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
{-# BUILTIN EQUALITY _≡_ #-}
data B : Set where
  t f : B
|}
      in
      let accept source = accepts ~bare:true ~options (relation ^ source) in
      let reject source = rejects ~bare:true ~options (relation ^ source) in
      accept
        {|
transport : (x y : B) → x ≡ y → x ≡ y
transport x y p rewrite p = refl
reduced : transport t t refl ≡ refl
reduced = refl
witness : (x : B) → x ≡ x
witness x with x in eq
... | y = refl
|};
      reject "bad : (x y : B) → x ≡ y → x ≡ f\nbad x y p rewrite p = refl\n"
        "!=<";
      reject "bad : (x y : B) → x ≡ y → x ≡ y\nbad x y p rewrite p = _\n"
        "unsolved metavariable";
      reject "bad : (x : B) → x ≡ x → B\nbad x p rewrite p = x\n" "without K";
      reject "bad : (x : Set) → Set\nbad x with x in eq\n... | y = y\n"
        "this equality requires a carrier in Set";
      reject "bad : (x : B) → x ≡ x\nbad x with x in eq\n... | y = eq\n" "!=<");
  it "should ensure that rewrite replaces the left side in the goal" (fun () ->
      accepts
        (lemmas
       ^ {|
+-comm : ∀ m n → m + n ≡ n + m
+-comm zero n rewrite +-zero n = refl
+-comm (suc m) n rewrite +-suc n m | +-comm m n = refl
|}
        );
      rejects
        {|
+-zero : ∀ n → n + 0 ≡ n
+-zero zero = refl
+-zero (suc n) = refl
|}
        "!=<");
  it "should rewrite when the right side uses the original left side" (fun () ->
      accepts ~options:"{-# OPTIONS --without-K #-}\n"
        {|
pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

data Seen : ℕ → Set where
  seen : (n : ℕ) → Seen (pred n)

fixed : (n : ℕ) → n ≡ pred n → Seen n
fixed n eq rewrite eq = seen n

fixed-zero : fixed zero refl ≡ seen zero
fixed-zero = refl
|});
  it "should keep the original proof in scope while rewriting dependent types"
    (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      accepts ~options
        {|
data Check : (n : ℕ) → n ≡ zero → Set where
  ok : Check zero refl

prove : (n : ℕ) (p : n ≡ zero) → Check n p
prove n p rewrite p = ok

lift : (n : ℕ) (p : n ≡ zero) → (ℕ → Check n p) → Check n p
lift n p f rewrite p = f 0

reuse : (n : ℕ) (p : n ≡ zero) → Check n p
reuse n p rewrite p = (λ (_ : Check n p) → ok) (prove n p)

result : prove zero refl ≡ ok
result = refl
|};
      rejects ~options
        {|
bad : (n : ℕ) → n ≡ zero → zero ≡ zero
bad n p rewrite p = p
|} "!=<");
  it "should check reflexive rewrites using the original equality" (fun () ->
      let source =
        {|
collapse : {A : Set} (x : A) (p : x ≡ x) → p ≡ refl
collapse x p rewrite p = refl
|}
      in
      accepts ~options:"{-# OPTIONS --with-K #-}\n" source;
      rejects ~options:"{-# OPTIONS --without-K #-}\n" source
        "cannot eliminate the reflexive equation");
  it "should preserve hiding and relevance in the with-function" (fun () ->
      accepts "f : ℕ → ℕ\nf n with {n}\n... = n\n";
      accepts "f : ℕ → ℕ\nf n with .{n} | .(n) | n\n... | x | y = y\n";
      rejects "f : ℕ → ℕ\nf n with .(n)\n... | x = x\n" "x is irrelevant";
      rejects "f : ℕ → ℕ\nf n with .(n)\n... | zero = n\n... | suc k = n\n"
        "cannot match on an irrelevant argument");
  it "should check simultaneous inline with patterns for coverage" (fun () ->
      accepts
        {|
choose : (flag : Bool) → flag ≡ true → ℕ
choose flag proof with true ← flag | refl ← proof = 1

result : choose true refl ≡ 1
result = refl

data Box : Set where
  box : ℕ → Box

unbox : Box → ℕ
unbox value with box n <- value = n

contents : unbox (box 2) ≡ 2
contents = refl

successor : ℕ → ℕ
successor n with n ← suc n = n

shadowed : successor 2 ≡ 3
shadowed = refl
|};
      rejects {|
incomplete : Bool → ℕ
incomplete flag with true ← flag = 1
|}
        "incomplete pattern matching");
  it "should check inline with scrutinees before binding any patterns"
    (fun () ->
      rejects {|
bad : ℕ → ℕ
bad n with captured ← n | _ ← captured = n
|}
        "not in scope: captured";
      rejects {|
bad : ℕ → ℕ
bad n with captured ← n
... | m = m
|}
        "an inline with does not take separate clauses");
  it "should read an ellipsis after an absurd inline with as its sibling"
    (fun () ->
      accepts
        {|
pick : (n : ℕ) → (ℕ → ⊥) → Bool → ℕ
pick n no b with b
... | true with () ← no n
... | false = 2

picked : (no : ℕ → ⊥) → pick 0 no false ≡ 2
picked no = refl
|};
      rejects
        {|
pick : (n : ℕ) → (ℕ → ⊥) → Bool → ℕ
pick n no b with b
... | true with () ← no n
... | false | x = 2
|}
        "this with-clause has more patterns than its parent");
  it "should scope completed inline groups over following with expressions"
    (fun () ->
      accepts
        {|
chain : ℕ → ℕ
chain n with first ← suc n
        with second ← suc first
        with third ← suc (first + second)
        = third

chain-result : chain 1 ≡ 6
chain-result = refl

ordinary : ℕ → Bool → ℕ
ordinary n flag with x ← suc n | flag
                with x
... | true | y = x + y
... | false | y = n

ordinary-result : ordinary 1 true ≡ 4
ordinary-result = refl
|};
      rejects "bad : ℕ → ℕ\nbad n with n\n      with m ← n\n... | k = k\n"
        "an inline with item cannot follow an ordinary one");
  it "should ensure that a rewrite takes no pattern in the clauses below"
    (fun () ->
      let even =
        "even : ℕ → Bool\n\
         even zero = true\n\
         even (suc zero) = false\n\
         even (suc (suc n)) = even n\n"
      in
      (* The clauses below a rewrite and a with write a pattern for the with
     only. *)
      accepts
        (lemmas ^ even
       ^ {|
f : ∀ n → even (n + 0) ≡ even n
f n rewrite +-zero n with even n
... | true = refl
... | false = refl
g : ∀ m n → even (m + 0) ≡ even m → even (n + 0) ≡ even n
g m n p rewrite +-zero m | +-zero n with even m | even n
... | true | true = refl
... | true | false = refl
... | false | true = refl
... | false | false = refl
h : ∀ n → Bool → even (n + 0) ≡ even n
h n b with b
... | true rewrite +-zero n = refl
... | false rewrite +-zero n = refl
|}
        );
      rejects
        (lemmas ^ even
       ^ {|
f : ∀ n → even (n + 0) ≡ even n
f n rewrite +-zero n with even n
... | _ | true = refl
... | _ | false = refl
|}
        )
        "this with-clause has more patterns than its parent");
  it "should ensure that rewrite needs an equation" (fun () ->
      rejects "f : ∀ n → n + 0 ≡ n\nf n rewrite n = refl\n"
        "rewrite needs a proof of an equation";
      rejects "f : ∀ n → n + 0 ≡ n\nf n rewrite suc = refl\n"
        "rewrite needs a proof of an equation");
  it "should ensure that with-clauses follow their parent" (fun () ->
      accepts
        {|
classify : ℕ → ℕ
classify n with n
... | zero = 0
... | suc zero = 1
... | suc (suc _) = 2
a : classify 5 ≡ 2
a = refl
|};
      (* The parent's patterns can be repeated instead of an ellipsis. *)
      accepts
        {|
f : ℕ → Bool → ℕ
f n b with b
f n b | true = n
f n b | false = 0
|};
      (* Agda requires the clauses even when the abstracted type is
         empty, where coverage alone would accept. *)
      rejects "f : ℕ → ℕ\nf n with n\n"
        "[Syntax.MissingWithClauses] Missing with-clauses for function f";
      rejects "elim : {A : Set} → ⊥ → A\nelim x with x\n"
        "[Syntax.MissingWithClauses] Missing with-clauses for function elim";
      rejects "f : ℕ → ℕ\nf n with n\n... | zero = 0\n"
        "incomplete pattern matching");
  it "should reject dangling with-patterns even if the clause body checks"
    (fun () ->
      rejects "f : Set₁\nf | Set = Set\n" "[UnexpectedWithPatterns]";
      rejects "f : Bool → ℕ\nf true = 0\nf false | _ = 1\n"
        "[UnexpectedWithPatterns]";
      accepts "f : Bool → ℕ\nf b with b\nf b | true = 0\nf b | false = 1\n");
  it "should ensure that with-patterns match the abstracted values in number"
    (fun () ->
      rejects
        {|
f : ℕ → ℕ
f n with n
... | zero | zero = 0
... | suc _ | _ = 1
|}
        "this with-clause has more patterns than its parent";
      rejects
        {|
f : ℕ → ℕ → ℕ
f m n with m | n
... | zero = 0
... | suc _ = 1
|}
        "this with-clause has fewer patterns than its parent");
  it "should ensure that a with-clause may refine the parent's patterns"
    a_with_clause_may_refine_the_parent's_patterns;
  it "should resolve an ellipsis binder in lexical scope" (fun () ->
      accepts
        {|
choose : ℕ → Bool → ℕ
choose n b with b | suc n
... | true | n = n
... | false | _ = n

new : choose 3 true ≡ 4
new = refl

old : choose 3 false ≡ 3
old = refl

nested : ℕ → ℕ
nested n with suc n
... | n with suc n
...   | w = n + w

newest : nested 3 ≡ 9
newest = refl
|});
  it "should bind inline patterns before checking ordinary with branches"
    (fun () ->
      accepts
        {|
open import Agda.Builtin.Sigma

pair : ℕ → Σ ℕ (λ _ → ℕ)
pair n = n , suc n

choose : ℕ → Bool → ℕ
choose n b with (x , y) ← pair n | b
... | true with n
...   | zero = x
...   | suc _ = y
choose n b | false = y

chosen : choose 3 true ≡ 4
chosen = refl

otherwise : choose 3 false ≡ 4
otherwise = refl
|};
      accepts
        {|
from-inline : ℕ → Bool → ℕ
from-inline n b with k ← suc n | suc k | b
... | zero  | true  = 0
... | zero  | false = 0
... | suc j | true  = j
... | suc j | false = n

computed : from-inline 4 true ≡ 5
computed = refl
|});
  it "should keep the constraint on repeated names written in one clause"
    (fun () ->
      accepts
        {|
f : ℕ → ℕ
f n with suc n
f old | n = old + n

test : f 3 ≡ 7
test = refl
|};
      rejects "f : ℕ → ℕ\nf n with suc n\nf n | n = n\n"
        "repeated pattern variable: n";
      rejects "f : ℕ → ℕ\nf n with n | suc n\n... | k | k = k\n"
        "repeated pattern variable: k";
      rejects "f : ℕ → ℕ → ℕ\nf n n with suc n\n... | n = n\n"
        "repeated pattern variable: n");
  it "should apply the precedence of patterns and equations" (fun () ->
      accepts
        {|
from : {m n : ℕ} → m ≡ n → ℕ
from {m} _ = m

parent : ℕ → ℕ
parent n with suc n in n
... | x = n

child : ℕ → ℕ
child n with suc n in n
... | n = n

last : ℕ → ℕ
last n with suc n in eq | suc (suc n) in eq
... | x | y = from eq

parent-value : parent 3 ≡ 3
parent-value = refl

child-value : child 3 ≡ 4
child-value = refl

last-value : last 3 ≡ 5
last-value = refl
|});
  it "should ensure that an ellipsis needs a parent" (fun () ->
      rejects "f : ℕ → ℕ\n... | zero = 0\n" "ellipsis");
  it "should check termination through a separately checked clause" (fun () ->
      rejects
        {|
loop : ℕ → ℕ → ℕ
loop (suc o) (suc p) = 0
loop o zero with true
... | b rewrite refl {x = o} = loop o zero
loop zero (suc p) = 0
|}
        "termination checking failed for loop");
  it "should reject a separately checked clause that no branch selects"
    (fun () ->
      rejects
        {|
choose : ℕ → ℕ → ℕ
choose (suc o) (suc p) = 0
choose _ _ = 0
choose o zero with true
... | b rewrite refl {x = o} = 1
|}
        "this clause is unreachable and was not checked");
  let mapped =
    {|
data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A
map : {A B : Set} → (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs
data MAll (P : ℕ → Set) : Maybe ℕ → Set where
  nothing : MAll P nothing
  just : ∀ {x} → P x → MAll P (just x)
data All (Q : Maybe ℕ → Set) : List (Maybe ℕ) → Set where
  [] : All Q []
  _∷_ : ∀ {x xs} → Q x → All Q xs → All Q (x ∷ xs)
stale : (P : ℕ → Set) {f : ℕ → Maybe ℕ} (x : ℕ) → MAll P (f x) → ℕ
stale P x m = 0
count : (P : ℕ → Set) {v : ℕ} → MAll P (just v) → ℕ
count P (just p) = 1
|}
  in
  it "should type a constructor field at its abstracted type below a with"
    (fun () ->
      accepts
        (mapped
       ^ {|
g : (P : ℕ → Set) {f : ℕ → Maybe ℕ} (xs : List ℕ) → All (MAll P) (map f xs) → ℕ
g P [] [] = 0
g P {f} (x ∷ xs) (px ∷ pxs) with f x
... | nothing = 0
... | just v with just pv ← px = count P {v} px
h : (P : ℕ → Set) {f : ℕ → Maybe ℕ} (x v : ℕ) → f x ≡ just v → All (MAll P) (map f (x ∷ [])) → ℕ
h P {f} x v eq (px ∷ pxs) rewrite eq = count P px
|}
        );
      List.iter
        (fun clause ->
          rejects
            (mapped
           ^ {|
g : (P : ℕ → Set) {f : ℕ → Maybe ℕ} (xs : List ℕ) → All (MAll P) (map f xs) → ℕ
g P [] [] = 0
g P {f} (x ∷ xs) (px ∷ pxs) with f x
... | nothing = 0
|}
           ^ clause)
            (* As Agda 2.8.0, the field shows its pattern variable. *)
            "MAll P (just v) !=< MAll P (f ")
        [
          "... | just v = stale P {f} x px\n";
          "g P {f} (y ∷ ys) (py ∷ pys) | just v = stale P {f} y py\n";
        ]);
  it "should reject a forced name whose type changes under abstraction"
    (fun () ->
      rejects
        (mapped
       ^ {|
data Eq (A : Set) (a : A) : A → Set where
  rfl : Eq A a a
k : (P : ℕ → Set) (f : ℕ → Maybe ℕ) (n : ℕ) (a b : MAll P (f n)) → Eq (MAll P (f n)) a b → ℕ
k P f n a b rfl with f n
... | nothing = 0
... | just v = stale P {f} n b
|}
        )
        "ill-typed pattern after with abstraction: b");
  it "should split an abstracted value before the equations that mention it"
    (fun () ->
      (* Pinned Agda 2.8.0 accepts [lemma] and reports the last clause of
         [again] unreachable. *)
      let clauses name =
        Printf.sprintf
          "%s : ∀ (f : ℕ → Bool) x → f x ≡ true → ℕ\n\
           %s f x eq with f x\n\
           %s f x refl | true = 0\n\
           %s f x () | false\n"
          name name name name
      in
      accepts (clauses "lemma");
      rejects
        (clauses "again" ^ "again f x refl | true = 1\n")
        "this clause is unreachable");
  it "should compute a catchall with local declarations in its own context"
    (fun () ->
      accepts
        {|
pick : Bool → ℕ → ℕ
pick true n = 1
pick b n = value b
  where
  value : Bool → ℕ
  value true = 2
  value false = n

first-clause : pick true 3 ≡ 1
first-clause = refl

catchall : pick false 3 ≡ 3
catchall = refl
|});
  it "should scope a where block on a with clause over its expressions"
    (fun () ->
      accepts
        {|
f : ℕ → ℕ
f n with g n
  where
  g : ℕ → ℕ
  g m = suc m
... | zero = zero
... | suc m = m

f-value : f 3 ≡ 3
f-value = refl
|};
      rejects
        {|
f : ℕ → ℕ
f n with g n
  where
  g : ℕ → ℕ
  g m = suc m
... | zero = g 0
... | suc m = m
|}
        "not in scope: g";
      rejects
        {|
f : ℕ → ℕ
f n with it
  where
  it : ℕ
  it = n
... | zero = zero
... | suc m = m
|}
        "cannot with on a variable bound outside this definition")
