let accepts, rejects = Source_cases.(accepts, rejects)
let pair = Copatterns_sources_test.pair

let register it =
  it "should align positional implicit variables in mixed field clauses"
    (fun () ->
      let options = Copatterns_sources_test.safe in
      let source value =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)
Pair = Σ Nat (λ _ → Nat)
f : {x y : Nat} → Nat → Pair
fst (f zero) = zero
snd (f {x} {y} zero) = %s
f (suc n) = n , n

law : (x y : Nat) → snd (f {x} {y} zero) ≡ x
law x y = refl
|}
          value
      in
      accepts ~bare:true ~options (source "x");
      rejects ~bare:true ~options (source "y") "!=<");
  it "should ensure that projections nest and take further arguments" (fun () ->
      accepts
        (pair
       ^ {|
nest : ℕ → (ℕ × Bool) × ℕ
fst (fst (nest n)) = n
snd (fst (nest n)) = false
snd (nest n) = n + n
a : nest 2 ≡ ((2 , false) , 4)
a = refl
later : ℕ → (ℕ × Bool) × ℕ
later n .fst .fst = n
later n .fst .snd = false
later n .snd = n + n
b : ∀ n → nest n ≡ later n
b n = refl
function : ℕ → (ℕ → ℕ) × Bool
fst (function n) m = n + m
snd (function n) = true
c : fst (function 2) 3 ≡ 5
c = refl
|}
        ));
  it "should keep hidden patterns on the field side of a projection" (fun () ->
      accepts
        {|record Smash (A : Set) : Set where
  field smash : {x y : A} → x ≡ y
open Smash {{...}}
instance
  law : {A : Set} {a b : A} → Smash (a ≡ b)
  smash {{law}} {x = refl} {refl} = refl
|};
      let prefix =
        {|record R : Set where
  field pick : {x : ℕ} → ℕ
open R
r : {x : ℕ} → R
|}
      in
      let result n =
        prefix ^ "pick r {x = n} = n\nproof : pick (r {1}) {2} ≡ " ^ n
        ^ "\nproof = refl\n"
      in
      accepts (result "2");
      rejects (result "1") "!=<";
      rejects (prefix ^ "pick r {n} {m} = n\n") "too many arguments";
      rejects
        {|record R : Set where
  field pick : {y : ℕ} → ℕ
open R
r : {x : ℕ} → R
pick r {x = n} = n
|}
        "unexpected hidden argument pattern");
  it "should align labelled arguments before the hidden field patterns"
    (fun () ->
      let prefix =
        {|record R : Set where
  field pick : {n : ℕ} → ℕ
open R
r : {a x : ℕ} → {{b : Bool}} → {n : ℕ} → R
|}
      in
      let clause patterns = prefix ^ "pick (r " ^ patterns ^ ") {n} = n\n" in
      let result patterns expected =
        clause patterns ^ "proof : pick (r {1} {2} {{true}} {3}) {4} ≡ "
        ^ expected ^ "\nproof = refl\n"
      in
      accepts (result "{x = x}" "4");
      accepts (result "{{b = b}}" "4");
      rejects (result "{x = x}" "3") "!=<";
      List.iter
        (fun patterns ->
          rejects (clause patterns)
            "unexpected hidden argument pattern before projection")
        [ "{x = x} {b = b}"; "{n = x} {n = y}"; "{{b = b}} {x = x}" ]);
  it "should ensure that hidden arguments stay in place" (fun () ->
      accepts
        (pair
       ^ {|
r : {A : Set} → ℕ → {B : Set} → ℕ × Bool
fst (r n) = n
snd (r {A} n {B}) = true
a : fst (r {ℕ} 4 {Bool}) ≡ 4
a = refl
|}
        );
      rejects
        (pair ^ "r : ℕ → ℕ → ℕ × Bool\nfst (r n) = n\nsnd (r n m) = true\n")
        "the projection fst applies to r after its 2 explicit arguments, but 1 \
         are matched here");
  it "should ensure that a qualified projection copy names its projection"
    (fun () ->
      (* [R.x] after [open M ℕ] is a copy that still projects. *)
      accepts
        {|
module M (A : Set) where
  record R : Set where
    field x : A
open M ℕ
r : R
r .R.x = 3
t : R.x r ≡ 3
t = refl
|});
  it "should reject an ellipsis among copattern clauses without a with"
    (fun () ->
      let pair =
        "record P : Set where\n  field\n    fst : ℕ\n    snd : ℕ\nopen P\n"
      in
      rejects
        (pair ^ "p : P\n... | x = 0\np .fst = 0\np .snd = 1\n")
        "an ellipsis needs a preceding with clause";
      rejects
        (pair ^ "p : P\np .fst = 0\n... | x = 0\np .snd = 1\n")
        "an ellipsis needs a preceding with clause")
