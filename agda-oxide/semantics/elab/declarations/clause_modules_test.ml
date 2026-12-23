let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should turn clause captures into parameters of the named module"
    (fun () ->
      accepts
        {|
module Parent (base : ℕ) where
  f : {A : Set} → (x : A) → ℕ → A
  f {A} x _ = helper
    module Captured where
      helper : A
      helper = x

  local : Captured.helper {ℕ} 2 91 ≡ 2
  local = refl

outside : Parent.Captured.helper 7 {ℕ} 2 91 ≡ 2
outside = refl

module Applied = Parent.Captured 7 {ℕ} 2 91
applied : Applied.helper ≡ 2
applied = refl

inferred = helper
  module Inferred where
    helper : ℕ
    helper = 5

computed : Inferred.helper ≡ inferred
computed = refl
|});
  it "should limit an exported where block to its qualified names" (fun () ->
      let parent =
        {|
f : ℕ → ℕ
f n = helper
  module Named where
    helper : ℕ
    helper = n
|}
      in
      rejects (parent ^ "bad : ℕ\nbad = helper\n") "not in scope: helper";
      rejects
        {|
f : ℕ → ℕ
f n = Named.helper
  module Named where
    helper : ℕ
    helper = n
|}
        "not in scope: Named.helper";
      rejects (parent ^ parent) "duplicate definition of f";
      rejects
        ("module Named where\n  value = 0\n" ^ parent)
        "duplicate definition of module Named";
      rejects "f : ℕ → ℕ\nf n = n\n  module Named where\n    missing : ℕ\n"
        "missing definition of missing";
      rejects
        "f : ℕ → ℕ\nf n = n\n  module Named where\n    bad : ℕ\n    bad = Set\n"
        "!=<");
  it "should export only the pattern variables of each named where module"
    (fun () ->
      accepts
        {|
f : ℕ → ℕ
f zero = helper
  module AtZero where
    helper = 7
f (suc n) = AtZero.helper
g : ℕ → ℕ
g zero = 0
g (suc n) = helper
  module AtSuccessor where
    helper = n
zero-case : AtZero.helper ≡ 7
zero-case = refl
later-clause : f 3 ≡ 7
later-clause = refl
successor-case : AtSuccessor.helper 5 ≡ 5
successor-case = refl
|};
      rejects
        {|
f : ℕ → ℕ
f (suc n) = AtZero.helper
f zero = helper
  module AtZero where
    helper = 7
|}
        "not in scope: AtZero.helper");
  it "should open public anonymous where names over the pattern variables"
    (fun () ->
      accepts
        {|
f : ℕ → ℕ
f zero = base
  module _ where
    base = 7
f (suc n) = helper
  module _ where
    helper = n + base
check : helper 2 ≡ 9
check = refl
|};
      rejects
        {|
f : ℕ → ℕ
f zero = base
f (suc n) = base
  module _ where
    base = 7
|}
        "not in scope: base");
  it "should keep the clause order of variables that a later split allocates"
    (fun () ->
      accepts
        {|
data Vec (A : Set) : ℕ → Set where
  []  : Vec A 0
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

f : (n : ℕ) → Vec ℕ n → ℕ → ℕ
f (suc n) (x ∷ xs) (suc k) = helper
  module Late where
    helper : ℕ
    helper = n + (x + k)
f _ _ _ = 0

late : Late.helper 1 2 (3 ∷ []) 4 ≡ 7
late = refl
|});
  it "should refuse a declaration that is no function after matching" (fun () ->
      let source pattern =
        "f : ℕ → ℕ\nf " ^ pattern
        ^ " = 0\n  module Named where\n    postulate T : Set\n"
      in
      accepts (source "n");
      rejects
        (source "(suc n)" ^ "f zero = 0\n")
        "a named where module exporting a non-function declaration with \
         matching")
