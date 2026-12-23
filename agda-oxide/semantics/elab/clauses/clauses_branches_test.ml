let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should keep checked calls when closing a local clause telescope"
    (fun () ->
      let source depth index rhs =
        Source.of_string
          (Printf.sprintf
             {|{-# OPTIONS --safe #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
dup : Nat → Nat → Nat
dup zero x = x
dup (suc n) x = dup n x + dup n x
build : Nat → Nat → Nat
build n = λ z → n + dup %d z
data Box (v : Nat → Nat) : Set where
  box : Box v
consume : (n : Nat) → Box (build n) → Nat
consume n v = run v
  where
    run : Box (build %s) → Nat
    run _ = %s
|}
             depth index rhs)
      in
      List.iter
        (fun eval_mode ->
          let check max_steps depth index rhs =
            Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
              (source depth index rhs)
          in
          Test.require
            (Result.is_ok (check 3_500 12 "n" "n"))
            "expanded the argument index";
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check 100 12 "n" "n")).kind;
          let reject index rhs expected =
            let error = Result.get_error (check 3_500 3 index rhs) in
            Test.assert_eq ~expected:Check.Typing error.kind;
            Test.require (Test.contains error.message expected) error.message
          in
          reject "(suc n)" "n" "!=<";
          reject "n" "_" "unsolved metavariable";
          reject "n" "missing" "not in scope: missing")
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should close a local module over the direct mutual telescope" (fun () ->
      let source ~refined depth slot proof =
        let clause =
          if refined then "test zero m p = refl\n  test (suc n) m p = refl"
          else "test n m p = refl"
        in
        Source.of_string
          (Printf.sprintf
             {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  branch : (Nat → Tree) → Tree

data Input (t : Tree) : Set where
  accept : Input t

module Pick (n : Nat) where
  value : Nat
  value = n

mutual
  grow : Nat → Nat → Tree
  grow zero n = leaf n
  grow (suc k) n = branch (λ _ → fork (grow k n) (grow k (suc n)))
  make : Nat → Set
  make n = Input (grow %d n)
  test : (n m : Nat) → make n → n ≡ n
  %s
    where
      module X = Pick %s
      aux : X.value ≡ n
      aux = %s
|}
             depth clause slot proof)
      in
      List.iter
        (fun eval_mode ->
          let check ?(refined = false) max_steps depth slot proof =
            Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
              (source ~refined depth slot proof)
          in
          Test.require
            (Result.is_ok (check 20_000 16 "n" "refl"))
            "expanded the checked mutual index";
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check 60 16 "n" "refl")).kind;
          Test.require
            (Result.is_ok (check ~refined:true 20_000 3 "n" "refl"))
            "lost a refinement of the first parameter";
          let reject ?(refined = false) slot proof expected =
            let error = Result.get_error (check ~refined 20_000 3 slot proof) in
            Test.assert_eq ~expected:Check.Typing error.kind;
            Test.require (Test.contains error.message expected) error.message
          in
          reject "m" "refl" "!=<";
          reject ~refined:true "m" "refl" "!=<";
          reject "n" "_" "unsolved metavariable";
          reject "n" "outside" "not in scope: outside")
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it
    "should infer a clause before coverage decides unrelated indexed \
     constructors" (fun () ->
      let source base body =
        {|
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
data Exp : Set where
  var : Nat → Exp
  app : Exp → Exp → Exp
mutual
  data Ne : Set where
    v : Nat → Ne
    ap : Ne → Nf → Ne
  data Nf : Set where
    ne : Ne → Nf
    z : Nf
mutual
  emb : Ne → Exp
  emb (v x) = var x
  emb (ap x y) = app (emb x) (norm y)
  norm : Nf → Exp
  norm (ne x) = emb x
  norm z = var zero
variable
  t : Exp
  u : Ne
  Γ S T : Nat
data Has : Nat → Exp → Nat → Set where
  base : ∀ {i} → Has Γ (var i) T
  pair : ∀ {x y} → Has Γ (app x y) T
  conv : Has Γ t S → S ≡ T → Has Γ t T
test : t ≡ emb u → Has Γ t T → Nat
|}
        ^ base
        ^ {|
test {_} {ap x y} refl pair = zero
test {_} {_} refl (conv p q) = |}
        ^ body ^ "\n"
      in
      let base = "test {_} {v x} refl base = zero" in
      let body = "suc (test refl p)" in
      accepts ~bare:true (source base body);
      rejects ~bare:true (source "" body) "incomplete pattern matching";
      rejects ~bare:true (source base "p") "!=< Nat");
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
        "incomplete pattern matching")
