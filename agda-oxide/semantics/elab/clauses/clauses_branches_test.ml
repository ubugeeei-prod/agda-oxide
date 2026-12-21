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
  it "should recheck a missing case after a use determines a local index"
    (fun () ->
      let source index =
        {|
open import Agda.Builtin.Nat using (Nat; suc; zero)
data R : Nat → Nat → Set where
  base : R zero zero
  step : ∀ {n m} → R n m → R (suc n) (suc m)
data T : Nat → Set where
  z : T zero
  s : ∀ {m} → T m → T (suc m)
drop : Nat → Nat → Nat
drop zero m = m
drop (suc n) zero = zero
drop (suc n) (suc m) = drop n m
P : Nat → Set
P m = ∀ {n} i → R n (drop i m) → T n → Nat
f : ∀ m → P m → P |}
        ^ index
        ^ {|
f m ih = helper
  where
    helper : P _
    helper zero (step r) (s t) = zero
    helper (suc i) r t = zero
|}
      in
      accepts ~bare:true (source "(suc m)");
      rejects ~bare:true (source "m") "incomplete pattern matching");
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
  it "should test every candidate before declaring a missing case empty"
    (fun () ->
      let family index =
        Printf.sprintf
          {|
copy : Bool → Bool
copy true = true
copy false = false
data Flag (b : Bool) : Bool → Set where
  first : Flag b true
  last : Flag b %s

test : (b x : Bool) → Flag b x → Bool
test b true _ = true
|}
          index
      in
      accepts (family "true");
      rejects (family "false") "incomplete pattern matching";
      rejects (family "(copy b)") "incomplete pattern matching");
  it "should stop testing emptiness after the first possible constructor"
    (fun () ->
      let source =
        let constructors =
          String.concat ""
            (List.init 24 (fun i ->
                 Printf.sprintf
                   "  d%d : {b : Bool} → A → A → A → D A (copy b)\n" i))
        in
        let repeat s = String.concat "" (List.init 12 (fun _ -> s)) in
        Source.of_string
          (Printf.sprintf
             {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
copy : Bool → Bool
copy true = true
copy false = false
data D (A : Set) : Bool → Set where
  first : A → D A true
%sdata X : Bool → Set where
  x : X true
f : %s(b : Bool) → X b → Bool
f %strue _ = true
|}
             constructors
             (repeat "D Bool true → ")
             (repeat "_ "))
      in
      List.iter
        (fun eval_mode ->
          let check max_steps =
            Check.run ~eval_mode ~max_steps ~path:"Demo.agda" source
          in
          Test.require
            (Result.is_ok (check 900))
            "traversed the remaining constructor fields";
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check 100)).kind)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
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
      accepts (recursive "  pattern; no-eta-equality\n");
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
        "incomplete pattern matching")
