let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  describe "termination branches" @@ fun it ->
  it
    "should still inspect calls passed through a continuation or a local \
     definition" (fun () ->
      let source clause =
        {|
pass : ℕ → (ℕ → ℕ) → ℕ
pass x k = k x
{-# INLINE pass #-}

f : ℕ → ℕ
f zero = pass zero λ x → pass x λ y → y
f (suc n) |}
        ^ clause ^ "\n"
      in
      accepts (source "= pass n λ x → f x");
      accepts (source "using p ← f n = pass n λ x → pass p λ y → y");
      List.iter
        (fun clause -> rejects (source clause) "termination checking failed")
        [
          "= pass (f (suc n)) λ x → x";
          "= pass (suc n) λ x → f x";
          "using p ← f (suc n) = pass n λ x → pass p λ y → y";
        ]);
  it "should keep the original input and scope in nested inline continuations"
    (fun () ->
      let source ?(input = "x") definition =
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
run : (x : Nat) → (P : Nat → Set) → ((y : Nat) → P y) → P x
run x P k = k x
{-# INLINE run #-}
pass : Nat → (Nat → Nat) → Nat
pass x k = run |}
        ^ input ^ {| (λ _ → Nat) k
{-# INLINE pass #-}
|} ^ definition
      in
      let clause body =
        "f : Nat → Nat\nf zero = zero\nf (suc n) = " ^ body ^ "\n"
      in
      let nested = clause "pass n λ x → pass (suc x) λ n → f x" in
      accepts ~bare:true (source nested);
      rejects ~bare:true
        (source ~input:"(suc x)" nested)
        "termination checking failed";
      List.iter
        (fun body ->
          rejects ~bare:true
            (source (clause body))
            "termination checking failed")
        [
          "pass n λ x → pass (suc x) λ n → f n";
          "pass (suc n) λ x → pass x λ y → f y";
          "pass (f (suc n)) λ x → pass x λ y → y";
        ];
      let step =
        {|record Step : Set where
  field next : Nat → Nat
open Step ⦃ ... ⦄ using (next)
|}
      in
      rejects ~bare:true
        (source (step ^ clause "pass (next n) λ x → pass x λ y → f n"))
        "No instance";
      rejects ~bare:true
        (source
           (step
          ^ {|mutual
  instance
    step : Step
    step .Step.next n = f n
  f : Nat → Nat
  f zero = zero
  f (suc n) = pass (next (suc n)) λ x → pass x λ y → y
|}
           ))
        "termination checking failed");
  it "should inspect every input of a projected inline continuation" (fun () ->
      let source pair field call =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
run : {A : Set} → (x : A) → (P : A → Set) → ((y : A) → P y) → P x
run x P k = k x
{-# INLINE run #-}
pass : {A : Set} → A → (A → Nat) → Nat
pass x k = run x (λ _ → Nat) k
{-# INLINE pass #-}
dup : Nat → Σ Nat (λ _ → Nat)
dup n = n , n
f : Nat → Nat
f zero = zero
f (suc n) = pass (dup %s) λ (p , q) →
              pass (suc %s) λ x0 →
              pass (x0 + x0 + x0) λ x1 →
              pass (x1 + x1 + x1) λ x2 →
              x2 + f %s
|}
          pair field call
      in
      accepts ~bare:true (source "n" "p" "n");
      List.iter
        (fun body ->
          rejects ~bare:true body "termination checking failed for f")
        [
          source "n" "p" "(suc n)";
          source "n" "(f (suc n))" "n";
          source "(f (suc n))" "p" "n";
        ]);
  it "should compare captured parameters through an indirect recursive call"
    (fun () ->
      let source arg =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
grow : Nat → Nat → Tree
grow zero n = leaf n
grow (suc k) n = fork (grow k n) (grow k (suc n))
data Input (t : Tree) : Set where
  accept : Input t
test : (n : Nat) → Input (grow 4 n) → Nat → Nat
test zero _ _ = zero
test (suc n) p m = aux m
  where
    mutual
      aux : Nat → Nat
      aux zero = n
      aux (suc k) = step %s
      step : Nat → Nat
      step j = aux j
|}
          arg
      in
      accepts ~bare:true (source "k");
      rejects ~bare:true (source "(suc k)")
        "termination checking failed for aux");
  it "should compare a where helper over the variables of its enclosing pattern"
    (fun () ->
      let source pattern argument =
        Printf.sprintf
          {|
f : ℕ → ℕ
f zero = zero
f (suc zero) = zero
f (suc (%s)) = g true
  where
  g : Bool → ℕ
  g false = zero
  g true = f (%s)
|}
          pattern argument
      in
      accepts (source "whole@(suc n)" "n");
      accepts (source "n" "n");
      rejects (source "whole@(suc n)" "whole") "termination checking failed";
      rejects (source "suc n" "suc n") "termination checking failed";
      accepts ~options:"{-# OPTIONS --termination-depth=2 #-}\n"
        (source "whole@(suc n)" "whole"));
  it "should ensure that a smaller argument must come from a pattern" (fun () ->
      (* The predecessor is computed, not matched, so nothing is known about it. *)
      rejects
        {|
pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n
f : ℕ → ℕ
f zero = zero
f (suc n) = f (pred (suc n))
|}
        "termination checking failed for f";
      (* Nor is a call argument simplified by computation. *)
      rejects "g : ℕ → ℕ\ng zero = zero\ng (suc n) = g (0 + n)\n"
        "termination checking failed for g";
      (* An argument solved by unification is looked through. *)
      accepts
        {|
data Vec (A : Set) : ℕ → Set where
  [] : Vec A zero
  _∷ᵛ_ : ∀ {n} → A → Vec A n → Vec A (suc n)
count : ∀ {A} {n} → Vec A n → ℕ
count [] = 0
count (x ∷ᵛ xs) = suc (count xs)
|});
  it "should keep the shape of a recursive argument inferred from a proof"
    (fun () ->
      let declarations =
        {|
pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n
postulate
  P : ℕ → Set
  down : ∀ {n} → P n → P (pred n)
  step : ∀ {n} → P (suc n) → P n

|}
      in
      let explicit =
        declarations
        ^ "go : (n : ℕ) → P n → ℕ\ngo zero p = zero\ngo (suc n) p = go "
      and implicit =
        declarations
        ^ "go : {n : ℕ} → P n → ℕ\ngo {zero} p = zero\ngo {suc n} p = go "
      in
      accepts (explicit ^ "n (down p)\n");
      accepts (explicit ^ "_ (step p)\n");
      accepts (implicit ^ "(step p)\n");
      rejects (implicit ^ "(down p)\n") "termination checking failed";
      rejects (explicit ^ "_ (down p)\n") "termination checking failed";
      rejects
        (explicit ^ "(pred (suc n)) (down p)\n")
        "termination checking failed");
  it "should compare a local definition's calls where it is used" (fun () ->
      let tree =
        {|
data _∼_⊔_ : ℕ → ℕ → ℕ → Set where
  ∼+ : ∀ {n} → n ∼ suc n ⊔ suc n
  ∼0 : ∀ {n} → n ∼ n ⊔ n
  ∼- : ∀ {n} → suc n ∼ n ⊔ suc n
data Tree : ℕ → Set where
  leaf : Tree 0
  node : ∀ {l r h} → Tree l → Tree r → l ∼ r ⊔ h → Tree (suc h)
|}
      in
      (* Matching [bal] in the with-function shows that [h] decreases at
         the uses of [p]. *)
      accepts
        (tree
       ^ {|
g : ∀ {h} → Tree (suc h) → ℕ
g (node leaf _ _) = 0
g (node t@(node _ _ _) _ bal) using p ← g t with bal
... | ∼+ = p
... | ∼0 = p
... | ∼- = p
|}
        );
      (* Without that match the with-function knows nothing about [h]. *)
      rejects
        (tree
       ^ {|
g : ∀ {h} → Tree (suc h) → ℕ
g (node leaf _ _) = 0
g (node t@(node _ _ _) _ bal) using p ← g t with bal
... | _ = p
|}
        )
        "termination checking failed for g";
      (* A definition reached through another is used as well. *)
      rejects
        {|
data T : Set where
  leaf : T
  node : T → T → T
g : T → ℕ
g leaf = 0
g (node l@(node _ _) r) with l
... | leaf = 0
... | node _ _ using m ← g l = m
g (node leaf r) = 1
|}
        "termination checking failed for g");
  it "should follow a with-abstracted value into the clauses that match it"
    (fun () ->
      (* Pinned Agda 2.8.0 inlines with-functions to check termination and
         accepts each of these, and rejects the last. *)
      accepts
        {|
f : ℕ → ℕ
f zero = 0
f (suc n) with suc n
... | zero = 0
... | suc m = f m
|};
      accepts
        {|
f : ℕ → ℕ
f zero = 0
f (suc n) with 3
... | zero = 0
... | suc m = f n
|};
      accepts
        {|
f : ℕ → ℕ
f zero = 0
f (suc n) with 0
... | zero = f n
... | suc m = 0
|};
      accepts
        {|
record Pair : Set where
  constructor _,_
  field
    fst snd : ℕ

split : ℕ → Pair
split n = n , n

f : ℕ → ℕ
f zero = 0
f (suc n) with split n
... | (a , b) = f n
|};
      rejects "f : ℕ → ℕ\nf n with 2\n... | zero = 0\n... | suc m = f m\n"
        "termination checking failed for f");
  Termination_domains_test.register it
