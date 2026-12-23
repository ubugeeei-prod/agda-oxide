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
|})
