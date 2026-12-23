let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)
let header = Metaprograms_sources_test.header

let () =
  describe "awaited goals" @@ fun it ->
  it "should supply equality endpoints before a macro inspects its goal"
    (fun () ->
      let source =
        header
        ^ {|
record Key (A : Set) : Set where
  field read : A → ℕ
open Key {{...}}
instance
  key : Key ℕ
  key .read x = x
macro
  prove : Term → TC ⊤
  prove h = bindTC (withNormalisation true (inferType h)) λ where
    (def _ _) → unify h (con (quote refl) [])
    _ → typeError []
need : (x : ℕ) → x ≡ 0 → ℕ
need x p = 7
result : ℕ
result = need (read zero) prove
postulate sumZero : (a b : ℕ) → a + b ≡ zero → b ≡ zero
postulate cancel : (a b c : ℕ) → (a + b) ≡ (a + c) → b ≡ c
join : ∀ {x y z : ℕ} → y ≡ x → y ≡ z → x ≡ z
join refl p = p
first : zero ≡ zero
first = refl
last : zero ≡ zero
last = join prove first
apply : ∀ {a b} {A : Set a} {B : A → Set b} → (∀ x → B x) → ∀ x → B x
apply f x = f x
flipEq : ∀ {a} {A : Set a} {x y : A} → x ≡ y → y ≡ x
flipEq refl = refl
|}
      in
      let applied n =
        source ^ "goal : " ^ n
        ^ " ≡ zero\ngoal = apply flipEq (join first prove)\n"
      in
      accepts (applied "zero");
      rejects (applied "1") "!=";
      let single a =
        source ^ "goal : zero ≡ zero\ngoal = sumZero " ^ a ^ " _ prove\n"
      in
      accepts (single "zero");
      rejects (single "1") "!=";
      accepts (source ^ "byGoal : zero ≡ zero\nbyGoal = cancel 2 _ _ prove\n");
      rejects (source ^ "bad : zero ≡ 1\nbad = cancel 2 _ _ prove\n") "!=")
