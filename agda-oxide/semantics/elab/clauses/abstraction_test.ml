let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "abstraction" @@ fun it ->
  it "should transport dependent pair evidence through successive rewrites"
    (fun () ->
      let source index =
        {|
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Sigma using (Σ; _,_)
postulate
  f : Nat → Nat
  law : ∀ n → f n ≡ n

module M (P : Nat → Nat → Set) (Q : ∀ x y → P x y → Set) where
  use : ∀ x y (p : P x y) → Q x y p → Nat
  use x y p q = x

  test : ∀ x y → Σ (P (f x) (f y)) (Q (f x) (f y)) → Nat
  test x y (p , q) = helper
    where
    helper : Nat
    helper rewrite law x | law y = use |}
        ^ index ^ " y p q\n"
      in
      accepts ~bare:true (source "x");
      rejects ~bare:true (source "(suc x)") "!=<");
  it "should transport a proof into the scrutinee following a local rewrite"
    (fun () ->
      let source clause =
        {|
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_)

postulate
  f : Nat → Nat
  law : ∀ n → f n ≡ n
  P : Nat → Set
  consume : ∀ n → P n → Nat

test : ∀ n → P (f n) → Nat
test n p = helper
  where
  helper : Nat
  helper |}
        ^ clause ^ "\n  ... | k = k\n"
      in
      accepts ~bare:true (source "rewrite law n with consume n p");
      rejects ~bare:true (source "with consume n p") "!=<";
      rejects ~bare:true (source "rewrite law n with consume (suc n) p") "!=<");
  it "should compare a partial definition with a lambda in a rewrite" (fun () ->
      let source body =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

step : (Nat → Nat) → Nat → Nat
step f n = f (suc n)

postulate
  F : (Nat → Nat) → Nat
  lemma : ∀ f → F (step f) ≡ zero

test : ∀ (f : Nat → Nat) → F (λ n → f |}
        ^ body ^ {|) ≡ zero
test f rewrite lemma f = refl
|}
      in
      accepts ~bare:true (source "(suc n)");
      rejects ~bare:true (source "(suc (suc n))") "!=<");
  it "should resolve overloaded constructors before abstracting the goal"
    (fun () ->
      let source index =
        {|
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_)
data Alt : Set where
  suc : Alt → Alt
data Box (n : Nat) : Set where
  box : (k : Nat) → n ≡ suc k → Box n
read : ∀ {n} → Box n → Nat
read (box k _) = k
postulate pick : (n : Nat) → Box n
test : ∀ n → n ≡ suc |}
        ^ index ^ {|
test n with pick n
... | box k p = p
|}
      in
      accepts ~bare:true (source "(read (pick n))");
      rejects ~bare:true (source "(suc (read (pick n)))") "!=<");
  it "should resolve overloaded constructors inside rewrite endpoints"
    (fun () ->
      let source index =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)

data Exp : Set where
  v : Nat → Exp
  sub : Exp → Nat → Exp
data Ne : Set where
  v : Nat → Ne

record Act (A B : Set) : Set where
  field _[_] : A → B → A
open Act {{...}}
instance
  act : Act Exp Nat
  Act._[_] act = sub

postulate
  f : Exp → Nat
  step : (t : Exp) → f t ≡ zero

test : ∀ n → f (sub (v zero) n) ≡ zero
test n rewrite step (v |}
        ^ index ^ {| [ n ]) = refl
|}
      in
      accepts ~bare:true (source "zero");
      rejects ~bare:true (source "n") "!=<");
  it "should shadow names across inline patterns but not within one" (fun () ->
      let source patterns =
        {|
data Pair : Set where
  pair : ℕ → ℕ → Pair
choose : ℕ → ℕ
choose n with |}
        ^ patterns ^ {| = k
result : choose 0 ≡ 2
result = refl
|}
      in
      accepts (source "pair k _ ← pair n n | k ← suc (suc n)");
      rejects
        (source "pair k k ← pair n n | k ← suc (suc n)")
        "repeated pattern variable: k";
      rejects (source "k ← suc n | k ← suc k") "not in scope: k");
  it "should infer a local with-function result from its branches" (fun () ->
      let select branches =
        {|open import Agda.Builtin.Nat using (_==_)

select : ℕ → ℕ
select n = helper n
  where
  helper : ℕ → _
  helper m with m == 0
|}
        ^ branches
      in
      accepts
        (select
           {|
  ... | true = 0
  ... | false = m

selected : select 3 ≡ 3
selected = refl
|});
      rejects (select {|
  ... | true = 0
  ... | false = true
|}) "!=<";
      rejects
        (select {|
  ... | true = _
  ... | false = _
|})
        "unsolved metavariable");
  it "should reject abstraction over a parameter of the enclosing clause"
    (fun () ->
      rejects
        {|
select : ℕ → ℕ
select n = helper n
  where
  helper : ℕ → _
  helper m with n
  ... | zero = m
  ... | suc predecessor = predecessor
|}
        "cannot with on a variable bound outside this definition");
  it "should transport both enclosing proofs into a local with branch"
    (fun () ->
      let source index =
        {|
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)

record R : Set where
  constructor box
  field idx : Nat
postulate mk : Nat → R

module M (P : Nat → Set) where
  keep : ∀ n → P n → P n
  keep n p = p
  combine : ∀ n → P n → P n → P n
  combine n x y = x

  use : (a : Σ Nat (λ n → P (R.idx (mk n)))) →
        P (R.idx (mk (Σ.fst a))) → P (R.idx (mk (Σ.fst a)))
  use (n , p) q = helper
    where
    helper : P (R.idx (mk n))
    helper with mk n
    ... | box k = combine k (keep |}
        ^ index ^ " p) q\n"
      in
      accepts ~bare:true (source "k");
      rejects ~bare:true (source "(suc k)") "!=<");
  it "should transport a captured argument to a global application" (fun () ->
      let source =
        {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

postulate
  P : Nat → Set
  f : Nat → Nat
  lemma : ∀ x → f x ≡ x
  consume : ∀ n → P n → P n

theorem : ∀ x → P (f x) → P x
theorem x p = local p
  where
  local : P (f x) → P x
|}
      in
      accepts ~bare:true (source ^ "  local q rewrite lemma x = consume x p\n");
      rejects ~bare:true (source ^ "  local q = consume x p\n") "!=<";
      rejects ~bare:true
        (source ^ "  local q rewrite lemma x = consume (suc x) p\n")
        "!=<");
  it "should transport a captured proof through a local rewrite" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source branch =
        {|
open import Agda.Builtin.Equality using (_≡_; refl)

data Empty : Set where
data Bit : Set where
  low high : Bit
data Dec (A : Set) : Set where
  yes : A → Dec A
  no : (A → Empty) → Dec A

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

same? : (x y : Bit) → Dec (x ≡ y)
same? low low = yes refl
same? high high = yes refl
same? low high = no λ ()
same? high low = no λ ()

lookup : (x : Bit) → Bit → Bit
lookup x y with same? x y
... | yes _ = high
... | no _ = low

same-refl : (x : Bit) → same? x x ≡ yes refl
same-refl low = refl
same-refl high = refl

lookup-self : (x : Bit) → lookup x x ≡ high
lookup-self x rewrite same-refl x = refl

module _ (P : Bit → Set) (fallback : P low) where
  theorem : (x : Bit) → P high → Bit → (y : Bit) → P (lookup x y)
  theorem x given captured replay rewrite sym (lookup-self x) = local replay
    where
    saved : P (lookup x x)
    saved = given
    use : P (lookup x x) → P high → P high
    use _ proof = proof
    local : (y : Bit) → P (lookup x y)
    local y with same? x y
    ... | yes _ |}
        ^ branch ^ "\n    ... | no _ = fallback\n"
      in
      let results =
        {|
data Witness : Bit → Set where
  low-proof : Witness low
  high-proof : Witness high

match : theorem Witness low-proof low high-proof high low ≡ high-proof
match = refl

miss : theorem Witness low-proof low high-proof high high ≡ low-proof
miss = refl
|}
      in
      List.iter
        (fun proof ->
          accepts ~bare:true ~options
            (source ("rewrite lookup-self x = " ^ proof) ^ results))
        [ "given"; "(given)" ];
      rejects ~bare:true ~options (source "= given") "!=< P high";
      rejects ~bare:true ~options
        (source "rewrite lookup-self x = fallback")
        "P low !=< P high";
      rejects ~bare:true ~options
        (source "rewrite lookup-self x = use saved given")
        "!=< P high";
      rejects ~bare:true ~options
        (source
           "rewrite lookup-self x with captured\n\
           \    ...   | low = given\n\
           \    ...   | high = given")
        "cannot with on a variable bound outside this definition");
  Abstraction_terms_test.register it;
  Abstraction_endpoints_test.register it;
  it "should ensure that a with-function computes like its clauses" (fun () ->
      accepts
        {|
_≤?_ : ℕ → ℕ → Bool
zero ≤? _ = true
suc m ≤? zero = false
suc m ≤? suc n = m ≤? n
max : ℕ → ℕ → ℕ
max m n with m ≤? n
... | true = n
... | false = m
a : max 3 7 ≡ 7
a = refl
b : max 7 3 ≡ 7
b = refl
|});
  it "should abstract a goal that mentions universes of a level variable"
    (fun () ->
      (* Pinned Agda 2.8.0 accepts this module. *)
      accepts ~options:"{-# OPTIONS --prop #-}\n"
        {|
open import Agda.Primitive
universe : (ℓ : Level) (n : ℕ) → Set (lsuc ℓ)
universe ℓ n with n
... | zero = Prop ℓ
... | suc _ = Set ℓ
computes : (ℓ : Level) → universe ℓ zero ≡ Prop ℓ
computes ℓ = refl
proof : (ℓ : Level) (n : ℕ) (P : Prop ℓ) → Set ℓ → ℕ
proof ℓ n P A with n
... | zero = 0
... | suc m = m
|});
  it "should recover constructor parameters beneath both paths of a square"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source face =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
data D (A : Set) : Set where
  base : A → D A
  squash : (x y : D A) (p q : x ≡ y) → p ≡ q
module _ {A : Set}
         (pick : ((x y : D A) (p q : x ≡ y) → |}
        ^ face
        ^ {|) → Bool)
         (T : Bool → Set) (t : T (pick squash)) where
  f : Bool → T (pick squash)
  f b with b
  ... | true = t
  ... | false = t
|}
      in
      accepts ~bare:true ~options (source "p ≡ q");
      rejects ~bare:true ~options (source "q ≡ p") "!=<");
  it "should abstract a tag without changing a discarded witness" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source =
        {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ; _,_)

pack : (b : Bool) → Σ Bool (λ x → b ≡ x)
pack b = b , (λ _ → b)

flip : Bool → Bool
flip true = false
flip false = true

choose : Bool → Bool
choose b with pack (flip b)
... | true , _ = true
... | false , _ = false

law : (b : Bool) → choose b ≡ flip b
law b with flip b
... | true = λ _ → true
... | false = λ _ → false
|}
      in
      accepts ~bare:true ~options source;
      rejects ~bare:true ~options
        (source ^ "\nbad : choose true ≡ true\nbad = λ _ → true\n")
        "true != false";
      rejects ~bare:true ~options
        (source
       ^ {|
bad : Bool → Bool
bad b with pack (flip b)
... | true , p = p
... | false , _ = false
|}
        )
        "!=<");
  it "should ensure that an abstraction that breaks a type is rejected"
    (fun () ->
      rejects
        {|
postulate
  A : Set
  f : A → A
  P : (x : A) → f x ≡ x → Set
bad : (x : A) (p : f x ≡ x) → P x p → A
bad x p q with f x
... | y = y
|}
        "the type of the generated with-function is not well-formed");
  it "should reject a rewrite that would erase a used binder" (fun () ->
      rejects
        {|
bad : (g : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ → ℕ) (n k : ℕ) →
      g (λ x → f x x) ≡ k → suc (g (f n)) ≡ suc k
bad g f n k p rewrite p = refl
|}
        "!=<");
  it "should ensure that keeping an equation needs the EQUALITY builtin"
    (fun () ->
      rejects ~bare:true
        {|
data N : Set where
  z : N
f : N → N
f n with n in eq
... | m = m
|}
        "this needs the EQUALITY builtin")

(* Generated with-abstraction over dependent types and rewrite, compared
   with pinned Agda 2.8.0. *)
let () =
  describe "dependent with differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* Each template comes right or, one time in four, with one mistake: a
     with-pattern that does not refine an argument, an abstraction that
     misses the term in a type, a rewrite that is missing or goes the
     wrong way, or a wrong equation. Where pinned Agda's choice is the
     question, such as a dotted or an undotted refined variable, both are
     generated. *)
  let generate state =
    let buffer = Buffer.create 512 in
    for d = 0 to pick state 3 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let line format =
        Printf.ksprintf (fun s -> Buffer.add_string buffer (s ^ "\n")) format
      in
      match pick state 16 with
      | 0 ->
          line "f%d : (n : ℕ) → Vec ℕ n → ℕ" d;
          line "f%d n xs with view n" d;
          line "f%d .zero nil | isZ = 0" d;
          line "f%d .(suc m) %s | isS m = %s" d
            (pick2 "(cons x xs)" "nil")
            (pick2 "x" "0")
      | 1 ->
          line "f%d : (m n : ℕ) → Vec ℕ m → Vec ℕ n → Bool" d;
          line "f%d m n xs ys with cmp m n" d;
          line "f%d m .m xs ys | same %s = eqv xs ys" d (pick2 "refl" "e");
          line "f%d m n xs ys | diff = false" d
      | 2 ->
          let equations =
            match (pick state 3, wrong) with
            | _, false -> "+-zero (m + suc n) | +-suc m n | +-comm m n"
            | 0, true -> "+-zero (m + suc n) | +-suc m n"
            | 1, true -> "+-suc m n | +-comm m n"
            | _, true -> "+-comm m n | +-zero (m + suc n) | +-suc m n"
          in
          line "f%d : ∀ m n → (m + suc n) + zero ≡ suc (n + m)" d;
          line "f%d m n rewrite %s = refl" d equations
      | 3 -> (
          line "f%d : (n : ℕ) (i : Fin n) → ℕ" d;
          line "f%d n i with n" d;
          match pick state 2 with
          | 0 ->
              line "f%d n () | zero" d;
              line "f%d n i | suc k = %s" d (pick2 "k" "i")
          | _ ->
              line "f%d n i | zero = 0" d;
              line "f%d n i | suc k = %s" d (pick2 "k" "i"))
      | 4 ->
          line "f%d : ∀ n → n ≡ n + zero" d;
          line "f%d n rewrite %s = refl" d (pick2 "+-zero n" "sym (+-zero n)")
      | 5 ->
          line "f%d : ∀ n → not (isZero n) ≡ isZero n → ⊥" d;
          line "f%d n e with isZero %s" d (pick2 "n" "(suc n)");
          line "f%d n () | true" d;
          line "f%d n () | false" d
      | 6 ->
          line "f%d : (n : ℕ) → Vec ℕ (n + zero) → Vec ℕ n" d;
          line "f%d n xs rewrite %s = xs" d (pick2 "+-zero n" "+-suc n zero")
      | 7 ->
          let n = pick state 5 in
          line "f%d : ℕ → ℕ" d;
          line "f%d n with view n" d;
          line "f%d .zero | isZ = 0" d;
          line "f%d .(suc m) | isS m with view m" d;
          line "f%d .(suc zero) | isS .zero | isZ = 1" d;
          line "f%d .(suc (suc k)) | isS .(suc k) | isS k = suc (suc k)" d;
          line "p%d : f%d %d ≡ %d" d d n (if wrong then n + 1 else n);
          line "p%d = refl" d
      | 8 ->
          line "f%d : (m n : ℕ) → m ≡ n → Vec ℕ m → Vec ℕ n" d;
          line "f%d m n e xs with e" d;
          line "f%d m %s e xs | refl = %s" d
            (if pick state 2 = 0 then ".m" else "n")
            (pick2 "xs" "nil")
      | 9 ->
          line "f%d : (m n : ℕ) → m ≡ n → Vec ℕ m → Vec ℕ n" d;
          line "f%d m n e xs rewrite %s = %s" d
            (if pick state 2 = 0 then "e" else "sym e")
            (pick2 "xs" "nil")
      | 10 ->
          let a = pick state 6 and b = pick state 6 in
          line "f%d : ℕ → ℕ → ℕ" d;
          line "f%d m n with m < n" d;
          line "f%d m n | true = n" d;
          line "f%d m n | false = m" d;
          line "p%d : f%d %d %d ≡ %d" d d a b (pick2 (max a b) (min a b + 7));
          line "p%d = refl" d
      | 11 ->
          line "f%d : ∀ m n → m + n ≡ n + m → ℕ" d;
          line "f%d m n e with m + n | %s" d (pick2 "+-comm m n" "e");
          line "f%d m n e | s | q = s" d
      | 12 ->
          line "f%d : (n : ℕ) (xs : Vec ℕ n) → Vec ℕ (n + zero)" d;
          line "f%d n xs with n + zero | +-zero n" d;
          line "f%d n xs | .n | refl = %s" d (pick2 "xs" "nil")
      | 13 ->
          line "f%d : ∀ m n → m ≡ suc n → Fin m" d;
          line "f%d m n e rewrite %s = fz" d (pick2 "e" "sym e")
      | 14 ->
          line "f%d : (n : ℕ) → Vec Bool n → Bool" d;
          line "f%d n xs with n" d;
          line "f%d n nil | zero = true" d;
          line "f%d n %s | suc k = x" d (pick2 "(cons x xs)" "nil")
      | _ ->
          line "f%d : (m n : ℕ) → m ≡ n → n ≡ m" d;
          line "f%d m n e with %s" d (pick2 "e" "m");
          line "f%d m n e | %s = refl" d (pick2 "refl" "k")
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude
    ^ {|open import Agda.Builtin.Nat using (_<_)
data Vec (A : Set) : ℕ → Set where
  nil : Vec A zero
  cons : ∀ {n} → A → Vec A n → Vec A (suc n)
data Fin : ℕ → Set where
  fz : ∀ {n} → Fin (suc n)
  fs : ∀ {n} → Fin n → Fin (suc n)
data View : ℕ → Set where
  isZ : View zero
  isS : ∀ m → View (suc m)
view : ∀ n → View n
view zero = isZ
view (suc m) = isS m
data Same (m n : ℕ) : Set where
  same : m ≡ n → Same m n
  diff : Same m n
cmp : ∀ m n → Same m n
cmp zero zero = same refl
cmp (suc m) (suc n) with cmp m n
... | same refl = same refl
... | diff = diff
cmp _ _ = diff
eqv : ∀ {n} → Vec ℕ n → Vec ℕ n → Bool
eqv nil nil = true
eqv (cons x xs) (cons y ys) = eqv xs ys
not : Bool → Bool
not true = false
not false = true
isZero : ℕ → Bool
isZero zero = true
isZero (suc _) = false
sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl
cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl
+-zero : ∀ n → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) = cong suc (+-zero n)
+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)
+-comm : ∀ m n → m + n ≡ n + m
+-comm zero n = sym (+-zero n)
+-comm (suc m) n rewrite +-suc n m = cong suc (+-comm m n)
|}
    ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "W%d" i, generate state))
  in
  match Sys.getenv_opt "AGX_DEPENDENT_WITH_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_DEPENDENT_WITH_SEED") in
          let count = int_of_string (Sys.getenv "AGX_DEPENDENT_WITH_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases seed count))
  | None ->
      (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 1, in order:
         [A]ccepted or [R]ejected. agx agrees on every case. *)
      let agda =
        "RRRRAARARRARAAAAAAAARRRARRAAAAAAARARAAAAARAAAAARAARRAAARAAARRAARRRARAAARRAARAARAARARRAAAARRARAAAAARAAARRRAARAAAARAAARRAARRRAAAAARAAARAAARRRAARRARRAAAAAAAARARRARRAAARRAAAARARAAAARAARARRRRARAAARARARAAAAAAARARRARARAARARRRRAARRAARARARRRAAARAAARRARRARAARARAARARAARARAAARARAARRRRAAAAARARRAAAAAARAAAAAAAARRRARARAAARRAARARAARARARAAAARAARARAARARRRAAARARRAAARRRRAAARRARARRRAARAARAARRARAARRRRARARARRAARARARARAAAARRAAAAAARAAARARRAARAAAARRARARAAAAARAAARARRAARARARRARAARRAARAARAAAAARARARAAARARAAARRRRRAAARARRAAARAARARARAARARRAAAAARRARRARAAARAAARARARAARRRRARARRAAARRAARARRAAAARRARRRRAARAAAAAAAAAAARAAAAARAAARARRAAAARAARAARAAAARAAAAAAAAARRAAARAAARRAAARARRAAAAARAARRARARARARRAARAARRAAARAAAAAAAARAAARARARRRARRRRRAAARAAAARRRAARRRAARAAARAAAAAAARARRAARRARAAARAAAAAARRARRRARRARRAAAAAAARAARAAAAAARRAARRARAAARRARAAARARARAARRRRRRAAARAAARRARARRAAARARRAAARRRRRAAARAAAAAARAAARARARAARAAARARAARAARARRAAAAAAAARRRRARARARRAARAAAAARRARRARRARRAARRARARRRRRAAAARRAAAARARAAAARAAAARRAAAAARAARAAAAAAAARAARAARRRARRARRRAAAARRAAARAARRRRAARAARARAARARRAARAARAAARAARARAAAARRARARAARRAAARRRAAAAAAAAAAARARRRRAAAARRRARRRRRRRAARARRRARAAAAAAAAAAARRAAARRARARRARAAARAAAAARRAARARARAARAAAARARARRARRRARAARRARAARAAAAARARARARAAARRRRARARRRARARAARAAARRAAAAAARAARARRRAAAAAAARRRRAAAAAAAARARAAARAARRRAAAAAARAARRRARAAAARRRRRARAAAAAARARRAARAAAARARRRAARAAARAARARRARARRARRRARARAARRAARAARRRRRAAAAAAARAAARAAAARRARARARRRAAAAAARAARRAAARARRAAARAARRARAAARAARAAAAAAAAAAAARAARRRARRARRAAARARAAARRAARARARAARRRARRRAAARRAAAARRAARAAAARAAAAAARRRAAAAAAARAAAAAARARRARAARRAAAAARAARRAARARARARRRAAAAARRARAARARARRRAARARRARAARRRRAARRAAAAAARAAAARARRARAAARRARARRRRAARAARARARRARARARRAARAAAARRRRARRRARRAAAARAARRRRRRAAAAARAARARAARRARRRARARRAAAAARAARAAAAARAARRARRRRRRAARRARRRRAAAAARAAAAAAAAAARARAAARARAAARAARRAAAAAARAAARAAAAARRRAAARAARARARAAARAAAAAAAAARAARRRRRRAARARRRAAARRRARRRAARARRRARAAARAAAARAAARARRRAAARAARRARARAAARAARARARAARARAAAARRRARAAAARAAARRRARAAARAAAARRARAAAAAAARAARRARRARARARAAAAAAAARAARAAARRRRAAARRARARRRRAAAAAAARARARRRRRARARRAAARAAARRAARRAAARRRAARRAAAARRRARRAAARAAAARARRRRRAAAARAAAAARARARARARAARARAAAAARAAARRARRARARRAAAAAAAAAAARRARRARAAARARAARARAAAAARAARRAAAAAAARAARRAARRARAARARRARRAAAARAAAARRRARRRRARRARARAAARARRRAARARARARRARRRAAARAAARARAAARRAAAAAARRAAARAARAARARARARARRARRARAARAAAAAAAAAAARRARRRRRRAAAARRRAAARARARRAAAAAARARAARRRRRRAAARARARAAAARAAAARRRAAARRARAAARAAAARAARARAARAARRRAAAARAAAARAARRRRARRARAAAAAAARAARRARARAARAAARRAARRRAAARARRARARARAARAAAAARAAARAAAAARAARRARARARRRAARAAAAAAARRRRARRAAAARARARRRRRRRAARAARAARAAAAARRAAARRARRAARAAARRAARAAAAAARRRARRRRARARAAARRAAAAARARRARRAARARRAARARAARARAARARARRAAAARAAARRRRAARAAAAAARRARAAARARRAAARRRAAARRARRRAAAAAAAAAAAARAARAAAAAARAARARAAAARAARAAARAARAARRRARRRRAAARAARAARRARAARAAAAARARARAARRRAAAAARARAARRRRRRRRAARRRARRRARRAAARARRAARAARRARRRRRAARAAARARARRARAAARRAARAARAARRRAAAARRARAAARRRARARAARAAARARRARARARRARAAAARAARRAAARARAARRAAAAARRAARARAARAAAAAAARARRARRRAAAAARARRARRRAARRARAARRRARRRAAARAARARAARAAARAAAAAARRRAARARRAAAAAAAAARARARAAARRAAARRAARARRAARAARARARRARAAAAARRARAARRARARRRAARAAARAAAARRRAARAARAARAAAARAAAAAAAARRARARAAARRAARARARARAAARARA"
      in
      it "should check generated dependent with and rewrite as pinned Agda does"
        (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"45f2cd9abd52226023facb322dc260e2"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "W%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
