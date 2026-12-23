let accepts, rejects = Source_cases.(accepts, rejects)

let indexed =
  {|
postulate
  V : (A : Set) → ℕ → Set
  P : ∀ {A n} → V A n → Set
variable
  v : V _ _
  n : ℕ
|}

let register it =
  it "should generalize a level left open below a variable's binders" (fun () ->
      accepts
        {|
variable
  P : (n : ℕ) → Set _
  Q : (A : Set) → A → Set _
f : P 0 → P 0
f x = x
g : {A : Set} {a : A} → Q A a → Q A a
g x = x
small : (R : ℕ → Set) → R 0 → R 0
small R = f {P = R}
large : (R : ℕ → Set₁) → R 0 → R 0
large R = f {P = R}
larger : (R : (A : Set) → A → Set₂) → R ℕ 0 → R ℕ 0
larger R = g {Q = R}
|};
      rejects "variable P : (n : ℕ) → Set _\nf : P 0 → P 1\nf x = x\n"
        "P 0 !=< P 1");
  it "should capture the variable's declaring module parameters" (fun () ->
      accepts
        {|
module M (X : Set) where
  variable
    u : X

  module N (X : Set) where
    keep : (x : X) → u ≡ u
    keep x = refl

fromNat : M.N.keep ℕ Bool {u = 0} true ≡ refl
fromNat = refl
|};
      rejects
        {|
module M (X : Set) where
  variable
    u : X

  witness : X → X
  witness x = x

module N (X : Set) where
  open M ℕ using (u)

  proof : u ≡ u
  proof = refl
|}
        "a generalizable variable from a different module context");
  it "should generalize instance variables as instance arguments" (fun () ->
      let signature = "variable {{x}} : ℕ\np : x ≡ x → ℕ\n" in
      accepts (signature ^ "p {{x}} _ = x\n");
      rejects (signature ^ "p {x} _ = x\n") "unexpected hidden");
  it "should generalize only the parameters left open by the variable"
    (fun () ->
      accepts
        (indexed
       ^ "postulate Q : V ℕ 2 → Set\n\
          postulate thm : Q v\n\
          used : (w : V ℕ 2) → Q w\n\
          used w = thm {w}\n");
      rejects
        (indexed ^ "postulate thm : P v → V ℕ _\n")
        "unsolved metavariable";
      rejects
        (indexed ^ "variable x : V _ ?\npostulate thm : P x\n")
        "unsolved goal")
