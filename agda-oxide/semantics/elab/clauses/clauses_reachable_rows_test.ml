let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should check a family at every leaf of a reused clause" (fun () ->
      let source rhs =
        {|{-# OPTIONS --safe --lossy-unification #-}
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

choose : Bool → Bool → Bool
choose true y = y
choose false _ = false

law : (x y : Bool) → choose x y ≡ |}
        ^ rhs
        ^ {|
law true true = refl
law x y = refl

test : law false true ≡ refl
test = refl
|}
      in
      accepts ~bare:true (source "choose x y");
      rejects ~bare:true (source "y") "!=<");
  it "should infer the path body before specializing its integer index"
    (fun () ->
      let source left right =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Int using (Int; pos; negsuc)
open import Agda.Builtin.Cubical.Path using (_≡_)

data Line : Set where
  point : Nat → Line
  join : (p q : Line) → p ≡ q

F : Int → Set
F (pos zero) = Int
F (pos (suc m)) = Nat
F (negsuc m) = Nat

module Test (connect : {m : Int} → (x y : F m) → x ≡ y) where
  map : (m : Int) → Line → F m
  map (pos zero) (point n) = pos n
  map (pos (suc m)) (point n) = n
  map (negsuc m) (point n) = n
  map m (join p q i) = connect (map m %s) (map m %s) i
|}
          left right
      in
      accepts ~bare:true (source "p" "q");
      rejects ~bare:true (source "p" "p") "at the endpoint i1";
      rejects ~bare:true (source "q" "q") "at the endpoint i0");
  it "should compare partial arguments only on the endpoint face" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source extension point =
        {|open import Agda.Primitive.Cubical using (I; i0; Partial)
open import Agda.Builtin.Cubical.Sub using (Sub; primSubOut)
open import Agda.Builtin.Cubical.Path using (_≡_)
law : {A : Set} (x y : A) (ex ey : (i : I) (p : Partial i A) → Sub A i p)
    → primSubOut (ex i0 (λ _ → y)) ≡ x
law x y ex ey i = primSubOut (|}
        ^ extension ^ " i (λ _ → " ^ point ^ "))\n"
      in
      accepts ~bare:true ~options (source "ex" "x");
      rejects ~bare:true ~options (source "ey" "x") "at the endpoint i0";
      rejects ~bare:true ~options (source "ex" "y") "at the endpoint i1");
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
      rejects "f : Bool → ℕ\nf false = 0\nf true\n" "no right-hand side";
      (* An unreachable absurd clause must still name an empty case. *)
      let absurd last =
        "g : (b : Bool) → b ≡ true → Bool\ng false ()\ng true refl = true\n"
        ^ last
      in
      accepts (absurd "g false ()\n");
      rejects (absurd "g true ()\n") "this pattern is not absurd");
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
|})
