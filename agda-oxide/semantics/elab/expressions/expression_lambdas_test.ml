let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer the caller's label and bind the local lambda name" (fun () ->
      let source body label =
        {|open import Agda.Builtin.Nat using (Nat; zero)
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
test : Nat
test = case (λ {v = x} (n : Nat) → |}
        ^ body ^ ") of λ f → f {" ^ label ^ " = zero} zero\n"
      in
      accepts ~bare:true (source "x" "v");
      rejects ~bare:true (source "x" "x") "unexpected hidden argument";
      rejects ~bare:true (source "v" "v") "not in scope: v");
  it "should check explicit unrestricted lambda binders against their domains"
    (fun () ->
      let source body =
        "open import Agda.Builtin.Nat using (Nat; zero)\n" ^ body
      in
      let options = "{-# OPTIONS --no-erasure --warning=error #-}\n" in
      accepts ~bare:true ~options
        (source
           "f : (@ω n : Nat) → {@ω p q : Nat} → Nat → Nat\n\
            f = λ n {@ω p q : Nat} (@plenty _ : Nat) → p");
      accepts ~bare:true ~options
        (source "f = λ {@ω p q : Nat} (@ω _ : Nat) → q");
      let options = "{-# OPTIONS --erasure --warning=error #-}\n" in
      accepts ~bare:true ~options
        (source "f : (@0 n : Nat) → Nat\nf = λ n → zero");
      List.iter
        (fun body ->
          rejects ~bare:true ~options (source body) "WrongQuantityInLambda")
        [
          "f : (@0 n : Nat) → Nat\nf = λ (@ω n : Nat) → zero";
          "f : Nat → {@0 n : Nat} → Nat\nf = λ x {@plenty n} → zero";
        ];
      rejects ~bare:true ~options
        (source "f : Nat → Nat\nf = λ (@0 n : Nat) → zero")
        "an erased lambda binder");
  it "should ensure that lambdas need a function type" (fun () ->
      rejects "bad : ℕ\nbad = λ x → x\n" "a lambda cannot have the type";
      accepts "f : ℕ → ℕ → ℕ\nf = λ x y → x + y\n";
      accepts "f : (A : Set) → A → A\nf = λ A (x : A) → x\n";
      rejects "f : (A : Set) → A → A\nf = λ A (x : ℕ) → x\n" "!=<";
      (* Without an expected type the binder's type is found from its use. *)
      accepts "a : (λ x → x + 1) 1 ≡ 2\na = refl\n");
  it "should reject refutable, repeated, or irrelevant lambda patterns"
    (fun () ->
      rejects "bad : ℕ → ℕ\nbad = λ (suc n) → n\n"
        "needs the constructor of a record with eta";
      rejects
        {|
record R : Set where
  no-eta-equality
  constructor wrap
  field
    value : ℕ

bad : R → ℕ
bad = λ (wrap v) → v
|}
        "needs the constructor of a record with eta";
      rejects
        {|
open import Agda.Builtin.Sigma
bad : Σ ℕ (λ _ → ℕ) → ℕ
bad = λ (x , x) → x
|}
        "repeated pattern variable: x";
      rejects
        {|
record Secret : Set where
  constructor pack
  field
    .hidden : ℕ

bad : Secret → ℕ
bad = λ (pack hidden) → hidden
|}
        "hidden is declared irrelevant";
      rejects
        {|
record Secret : Set where
  constructor pack
  field
    value : ℕ
    .hidden : ℕ
bad : ℕ
bad = (λ .((pack n p) : Secret) → n) (pack 1 2)
|}
        "an irrelevant pattern in a lambda binder";
      rejects
        {|
open import Agda.Builtin.Sigma
bad : .(Σ ℕ (λ _ → ℕ)) → ℕ
bad = λ (x , y) → x
|}
        "an irrelevant pattern in a lambda binder")
