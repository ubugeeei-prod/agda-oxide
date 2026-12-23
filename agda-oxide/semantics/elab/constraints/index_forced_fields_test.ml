let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should recover only fresh fields forced by a run-time constructor pattern"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      accepts ~options
        {|
next : ℕ → ℕ
next = suc
data D : ℕ → Set where
  c : (@0 n : ℕ) → D (next n)
pred : (n : ℕ) → D n → ℕ
pred .(suc m) (c m) = m
computed : pred 3 (c 2) ≡ 2
computed = refl
|};
      rejects ~options
        {|
postulate f : ℕ → ℕ
data D : ℕ → Set where
  c : (@0 n : ℕ) → D (f n)
bad : (n : ℕ) → D n → ℕ
bad n (c m) = n
|}
        "cannot use f n₁ as a run-time solution for n";
      rejects ~options
        "bad : (@0 n : ℕ) (m : ℕ) → suc n ≡ m → ℕ\nbad n m refl = m\n"
        "cannot use suc n as a run-time solution for m");
  it "should recover an earlier erased field from a nested list index"
    (fun () ->
      accepts ~options:"{-# OPTIONS --erasure #-}\n"
        {|
data D : List ℕ → Set where
  c : (@0 n : ℕ) (m k : ℕ) → D (m ∷ k ∷ n ∷ [])
pick : (xs : List ℕ) → D xs → ℕ
pick .(m ∷ k ∷ n ∷ []) (c n m k) = n
computed : pick (3 ∷ 4 ∷ 2 ∷ []) (c 2 3 4) ≡ 2
computed = refl
|});
  it "should recover only the run-time component of a parameterized index"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let pair =
        {|
data Pair (A B : Set) : Set where
  pair : @0 A → B → Pair A B
data D : Pair ℕ ℕ → Set where
  c : (@0 n m : ℕ) → D (pair n m)
pick : (p : Pair ℕ ℕ) → D p → ℕ
|}
      in
      accepts ~options
        (pair
       ^ {|
pick p (c n m) = m
computed : pick (pair 2 3) (c 2 3) ≡ 3
computed = refl
|}
        );
      rejects ~options
        (pair ^ "pick p (c n m) = n\n")
        "Variable n is declared erased");
  it "should recover just the run-time fields of a record index" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let pick ?(eta = "") ?(first = "@0 ") ?(quantity = "") field =
        Printf.sprintf
          {|
record Pair (A B : Set) : Set where
%s  constructor pair
  field
    %sfirst : A
    second : B
data D : Pair ℕ ℕ → Set where
  c : (@0 n m : ℕ) → D (pair n m)
pick : (%sp : Pair ℕ ℕ) → D p → ℕ
pick p (c n m) = %s
|}
          eta first quantity field
      in
      let result =
        "computed : pick (pair 2 3) (c 2 3) ≡ 3\ncomputed = refl\n"
      in
      accepts ~options (pick "m" ^ result);
      accepts ~options (pick ~eta:"  no-eta-equality\n" "m" ^ result);
      rejects ~options (pick "n") "Variable n is declared erased";
      rejects ~options (pick ~first:"." "n") "Variable n is declared erased";
      rejects ~options (pick ~quantity:"@0 " "m")
        "Variable m is declared erased");
  it "should keep a forced field erased when its index is erased" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let pick quantity =
        "data D : ℕ → Set where\n  c : (@0 n : ℕ) → D (suc n)\npick : ("
        ^ quantity ^ "x : ℕ) → D x → ℕ\npick x (c n) = n\n"
      in
      accepts ~options (pick "");
      rejects ~options (pick "@0 ") "Variable n is declared erased")
