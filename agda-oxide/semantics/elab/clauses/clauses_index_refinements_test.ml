let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should match an entire rigid dot application inside a refined index"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source call =
        Printf.sprintf
          {|
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
data Box (A : Set) : Set where
  box : A → Box A
data D : Set
each : D → D
data D where
  leaf : D
  mk : (x : Box D) (y z : D) → x ≡ box (each y) → D
each leaf = leaf
each (mk x y z q) = z
other : D → D
other leaf = leaf
other (mk x y z q) = z
mutual
  go : D → D
  go leaf = leaf
  go (mk x y z q) = step x y z q
  step : (x : Box D) (y z : D) → x ≡ box (each y) → D
  step x y z refl = %s
|}
          call
      in
      accepts ~bare:true ~options (source "go (each y)");
      let reject call =
        rejects ~bare:true ~options (source call) "termination checking failed"
      in
      reject "go (each z)";
      reject "go (each (each y))";
      reject "go (other y)";
      reject "go (mk x y z refl)";
      reject "step x y z refl");
  it "should use the index shape established by an indexed pattern" (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      let counter =
        {|
data Counter : ℕ → Set where
  finish : Counter zero
  step : {n : ℕ} → Counter n → Counter (suc n)

copy : {n : ℕ} → Counter n → Counter n
copy x = x

count : {n : ℕ} → Counter n → ℕ
count finish = zero
|}
      in
      accepts ~options
        (counter
       ^ {|
count (step rest) = suc (count (copy rest))

example : count (step (step finish)) ≡ 2
example = refl
|}
        );
      rejects ~options
        (counter ^ "count (step rest) = count (copy (step rest))\n")
        "termination checking failed for count";
      rejects ~options
        (counter ^ "count (step rest) = count (copy (step (step rest)))\n")
        "termination checking failed for count");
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
      rejects ~options (source "(next n rest)") "does not decrease")
