let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  describe "structural comparison" @@ fun it ->
  it "should ensure that structural recursion terminates" (fun () ->
      accepts
        {|
double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))
half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)
length : {A : Set} → List A → ℕ
length [] = 0
length (_ ∷ xs) = suc (length xs)
|});
  it "should recognise a variable written as the pair of its projections"
    (fun () ->
      let source call =
        {|
record Pair : Set where
  constructor _,_
  field fst snd : ℕ
open Pair

last : List Pair → ℕ
last [] = zero
last (x ∷ []) = fst x
last (x ∷ (y ∷ ys)) = last |}
        ^ call ^ "\n"
      in
      accepts (source "((fst y , snd y) ∷ ys)");
      rejects
        (source "((snd y , fst y) ∷ ys)")
        "termination checking failed for last";
      rejects
        (source "((fst x , snd x) ∷ (y ∷ ys))")
        "termination checking failed for last");
  it "should count descent inside a refined eta record but not the wrapper"
    (fun () ->
      let source argument =
        {|
record Row : Set where
  constructor row
  field val : ℕ

data View : Row → Set where
  next : (n : ℕ) → View (row (suc n))
  done : View (row zero)

view : (r : Row) → View r
view (row (suc n)) = next n
view (row zero) = done

count : Row → ℕ
count r with view r
... | done = zero
... | next n = count |}
        ^ argument ^ "\n"
      in
      accepts (source "(row n)");
      rejects (source "(row (suc n))") "termination checking failed for count");
  it "should retain data index refinements containing eta records" (fun () ->
      let options = "{-# OPTIONS --erasure --erase-record-parameters #-}\n" in
      let source call =
        {|
record Token : Set where
  constructor token
  field @0 val : ℕ

data Chain : (@0 ns : List Token) → Set where
  stop : Chain []
  next : ∀ {@0 tail} (@0 n : ℕ) → Chain tail → Chain (token n ∷ tail)

record Packed (@0 A : Set) (P : @0 A → Set) : Set where
  constructor pack
  field
    @0 key : A
    value : P key

pattern wrap x = record { key = _ ; value = x }

count : Packed (List Token) Chain → ℕ
count (wrap stop) = zero
count (wrap (next n rest)) = suc (count (wrap |}
        ^ call ^ "))\n"
      in
      accepts ~options (source "rest");
      rejects ~options (source "(next n rest)") "does not decrease");
  it "should preserve descent through a projected function field" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let program argument =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Sigma
data Tree : Set where
  leaf : Tree
  node : Σ (Bool → Tree) (λ _ → Bool) → Tree
choose : Σ (Bool → Tree) (λ _ → Bool) → Bool → Tree
choose p b = node p
walk : Tree → Bool
walk leaf = true
walk (node p) = walk (|}
        ^ argument ^ ")\n"
      in
      accepts ~bare:true ~options (program "fst p false");
      accepts ~bare:true ~options (program "p .fst false");
      let reject argument =
        rejects ~bare:true ~options (program argument)
          "termination checking failed for walk"
      in
      reject "node p";
      reject "choose p false";
      reject "node (fst p , true)");
  it "should combine a record projection with descent through a datatype"
    (fun () ->
      accepts
        {|
record More : Set
data Many : Set

record More where
  inductive
  constructor more
  field
    first : ℕ
    rest : Many

data Many where
  done : Many
  next : More → Many
open More

module _ (f : ℕ → ℕ) where
  map-more : More → More
  map-many : Many → Many

  first (map-more xs) = f (first xs)
  rest (map-more xs) = map-many (rest xs)

  map-many done = done
  map-many (next xs) = next (map-more xs)

example : first (map-more suc (more zero done)) ≡ suc zero
example = refl

count-more : More → ℕ
count-many : Many → ℕ
count-more xs = suc (count-many (xs .rest))
count-many done = zero
count-many (next xs) = count-more xs

two : count-many (next (more zero (next (more zero done)))) ≡ 2
two = refl
|});
  it "should reject a cycle that projects and rebuilds the same record"
    (fun () ->
      rejects
        {|
record Box : Set where
  constructor box
  field get : ℕ
open Box

from-box : Box → ℕ
from-nat : ℕ → ℕ
from-box x = from-nat (get x)
from-nat n = from-box (box n)
|}
        "termination checking failed");
  it "should require strict descent beyond eta-record wrappers" (fun () ->
      let wrappers directive =
        {|
record WrapA : Set
record WrapB : Set

record WrapA where
  inductive
|}
        ^ directive
        ^ {|
  constructor into-a
  field get-b : WrapB

record WrapB where
  inductive
|}
        ^ directive
        ^ {|
  constructor into-b
  field get-a : WrapA
open WrapB

count-a : WrapA → ℕ
count-b : WrapB → ℕ
count-a (into-a value) = count-b value
count-b value = count-a (get-a value)
|}
      in
      rejects (wrappers "") "cannot match on the record WrapA";
      rejects (wrappers "  eta-equality") "termination checking failed");
  it
    "should ensure that recursion under a with or a local definition is tracked"
    (fun () ->
      accepts
        {|
_≤?_ : ℕ → ℕ → Bool
zero ≤? _ = true
suc m ≤? zero = false
suc m ≤? suc n = m ≤? n
insert : ℕ → List ℕ → List ℕ
insert x [] = x ∷ []
insert x (y ∷ ys) with x ≤? y
... | true = x ∷ y ∷ ys
... | false = y ∷ insert x ys
sum : List ℕ → ℕ
sum [] = 0
sum (x ∷ xs) = go x
  where
  go : ℕ → ℕ
  go n = n + sum xs
|};
      rejects {|
f : ℕ → ℕ
f n with n
... | m = f m
|}
        "termination checking failed");
  it "should compare arguments with patterns as Agda's compareTerm' does"
    (fun () ->
      (* Pinned Agda 2.8.0 rejects the first: it counts the closed [zero]
         below [suc zero], but keeps only the least informative of the
         composed calls, and the call itself repeats without a decrease.
         The same holds with the literal [0] and the pattern [1]. *)
      rejects
        "f : ℕ → ℕ → ℕ\n\
         f zero y = zero\n\
         f (suc zero) y = f y zero\n\
         f (suc (suc x)) y = y\n"
        "termination checking failed for f";
      rejects
        "f : ℕ → ℕ → ℕ\nf zero y = zero\nf 1 y = f y 0\nf (suc (suc x)) y = y\n"
        "termination checking failed for f";
      (* Agda accepts these: [suc zero] is below [suc (suc zero)]; an
         increase by one is cancelled by a decrease by two; a nullary
         constructor is not larger than any pattern. *)
      accepts
        {|f : ℕ → ℕ → ℕ
f zero y = zero
f (suc zero) y = y
f (suc (suc zero)) y = f y (suc zero)
f (suc (suc (suc x))) y = y
g : ℕ → ℕ → ℕ
g zero y = zero
g (suc zero) y = y
g (suc (suc x)) y = g (suc y) x
mutual
  h : ℕ → ℕ → ℕ
  h zero y = suc (k y)
  h (suc x) zero = l x
  h (suc x) (suc y) = suc (l x)
  k : ℕ → ℕ
  k zero = zero
  k (suc zero) = zero
  k (suc (suc x)) = l (suc x)
  l : ℕ → ℕ
  l x = h zero zero
|};
      (* [suc n] is not a part of [suc (suc (suc k))]: its field [n] is no
         constructor pattern. [g 3 3] loops, and Agda rejects it. *)
      rejects
        "g : ℕ → ℕ → ℕ\ng (suc (suc (suc k))) n = g (suc n) n\ng _ _ = zero\n"
        "termination checking failed for g";
      (* Swapping the fields of a pair is no decrease, whichever field each
         projection names. *)
      rejects
        {|data _×_ (A B : Set) : Set where
  _,_ : A → B → A × B
record P : Set where
  constructor _&_
  field
    one : ℕ
    two : ℕ
swap : ℕ × ℕ → ℕ
swap (a , b) = swap (b , a)
turn : P → ℕ
turn (a & b) = turn (b & a)
|}
        "termination checking failed for swap";
      (* A loop that does not decrease stays rejected. *)
      rejects
        "f : ℕ → ℕ → ℕ\n\
         f zero y = zero\n\
         f (suc zero) y = f y (suc zero)\n\
         f (suc (suc x)) y = y\n"
        "termination checking failed for f")
