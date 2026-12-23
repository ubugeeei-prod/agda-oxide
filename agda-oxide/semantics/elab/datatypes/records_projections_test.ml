let accepts, rejects = Source_cases.(accepts, rejects)

let register ~pair it =
  it "should ensure that fields become projections" (fun () ->
      accepts
        (pair
       ^ {|
p : Pair ℕ Bool
p = 1 , true
a : fst p ≡ 1
a = refl
b : Pair.snd p ≡ true
b = refl
swap : ∀ {A B} → Pair A B → Pair B A
swap q = snd q , fst q
c : fst (swap p) ≡ true
c = refl
|}
        );
      (* Projections are not in scope until the record module is opened. *)
      rejects
        {|
record R : Set where
  field
    n : ℕ
x : R → ℕ
x r = n r
|}
        "not in scope: n")
