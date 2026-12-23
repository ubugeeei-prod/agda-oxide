let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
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
  it "should ensure that every case needs a clause" (fun () ->
      accepts
        "f : Bool → Bool → ℕ\n\
         f true true = 0\n\
         f true false = 1\n\
         f false _ = 2\n";
      rejects "f : Bool → Bool\nf true = false\n" "incomplete pattern matching";
      rejects "f : ℕ → ℕ → ℕ\nf zero zero = 0\nf (suc n) m = 1\n"
        "incomplete pattern matching";
      rejects "f : Bool → ℕ\n" "missing definition")
