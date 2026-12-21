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
  (* Sized cases agree with pinned Agda 2.8.0. A variable of type [Size< i]
     is below [i] only where Agda's [usableSizeVars] admits it. *)
  let sized = "{-# OPTIONS --sized-types #-}\n" in
  let unguarded = "{-# OPTIONS --sized-types --no-guardedness #-}\n" in
  let size = "open import Agda.Builtin.Size\n" in
  let accessible =
    size
    ^ {|data Acc (i : Size) : Set where
  acc : ((j : Size< i) → Acc j) → Acc i
|}
  in
  let unit = "record ⊤ : Set where\n" in
  let below declaration =
    size ^ unit ^ declaration
    ^ {|
postulate
  any : ∀ i → Below i
f : ∀ i → Below i → ⊤
f i (below j) = f j (any j)
|}
  in
  let thunk =
    {|record S (i : Size) : Set where
  coinductive
  field force : ∀ {j : Size< i} → S j
open S
|}
  in
  let successors =
    size
    ^ {|data Nat : Size → Set where
  zero : ∀ {i} → Nat (↑ i)
  suc : ∀ {i} → Nat i → Nat (↑ i)
postulate
  any : ∀ i → Nat i
|}
  in
  it "should not count a plain size argument below its bound" (fun () ->
      rejects ~options:sized
        (accessible
       ^ {|wf : ∀ i → (j : Size< i) → Acc j
wf i j = acc (wf j)
stuck : Acc ∞ → ⊥
stuck (acc f) = stuck (f ∞)
absurd : ⊥
absurd = stuck (wf (↑ ∞) ∞)
|}
        )
        "termination checking failed for wf";
      rejects ~options:sized
        (accessible
       ^ {|wf : ∀ i → (j : Size< i) → Acc j
wf i j = acc go
  where
  go : (k : Size< j) → Acc k
  go k = wf j k
|}
        )
        "termination checking failed for wf");
  it "should read the sizes of a clause with literal and equality patterns"
    (fun () ->
      (* [refl]'s target index is its parameter, which aliases no field,
         and the literal column binds nothing. *)
      accepts ~options:sized
        (below
           "data Below (i : Size) : Set where\n  below : Size< i → Below i\n"
        ^ {|g : (n : ℕ) → n ≡ n → ∀ i → Below i → ⊤
g 0 refl i (below j) = g 0 refl j (any j)
g (suc n) refl i b = g n refl i b
|}
        ));
  it "should count a size bound by a constructor pattern below its bound"
    (fun () ->
      accepts ~options:sized
        (size
       ^ {|data Nat (i : Size) : Set where
  zero : Nat i
  suc : (j : Size< i) → Nat j → Nat i
postulate
  sub : ∀ i → Nat i → Nat ∞ → Nat i
div : ∀ i → Nat i → Nat ∞ → Nat i
div i zero m = zero
div i (suc j n) m = suc j (div j (sub j n m) m)
|}
        );
      (* The index of the constructor's target identifies its field with
         the matched variable's index. *)
      accepts ~options:sized
        (size
       ^ {|data Nat : Size → Set where
  zero : ∀ {i} → Nat i
  suc : ∀ {i} (j : Size< i) → Nat j → Nat i
postulate
  sub : ∀ {i} → Nat i → Nat ∞ → Nat i
div : ∀ i → Nat i → Nat ∞ → Nat i
div i zero m = zero
div i (suc j n) m = suc j (div j (sub n m) m)
|}
        );
      accepts ~options:sized
        (below
           "data Below (i : Size) : Set where\n  below : Size< i → Below i\n");
      accepts ~options:sized
        (below
           "record Below (i : Size) : Set where\n\
           \  inductive\n\
           \  no-eta-equality\n\
           \  pattern\n\
           \  constructor below\n\
           \  field j : Size< i\n");
      (* A record with eta, or one not declared inductive, may be
         coinductive for all Agda knows. *)
      rejects ~options:sized
        (below
           "record Below (i : Size) : Set where\n\
           \  constructor below\n\
           \  field j : Size< i\n")
        "termination checking failed for f";
      rejects ~options:sized
        (below
           "record Below (i : Size) : Set where\n\
           \  no-eta-equality\n\
           \  pattern\n\
           \  constructor below\n\
           \  field j : Size< i\n")
        "termination checking failed for f");
  it "should count sizes after a coinductive projection only" (fun () ->
      (* The clause is eta-expanded over [(k : Size< j) → S k]. *)
      accepts ~options:unguarded
        (size
       ^ {|record S (i : Size) : Set where
  coinductive
  field force : (k : Size< i) → S k
open S
f : ∀ i → (j : Size< i) → S j
f i j .force = f j
|}
        );
      rejects ~options:sized
        (size
       ^ {|record R (i : Size) : Set where
  inductive
  no-eta-equality
  field out : (j : Size< i) → R j
open R
f : ∀ i → R i
f i .out j = f j
|}
        )
        "termination checking failed for f-out";
      (* A column without structural descent under --without-K still offers
         its variable. *)
      accepts
        ~options:"{-# OPTIONS --sized-types --without-K --no-guardedness #-}\n"
        (size
       ^ {|record S (i : Size) : Set₁ where
  coinductive
  field force : (A : Set) → {j : Size< i} → S j
open S
f : ∀ i → S i
f i .force A {j} = f j
|}
        ));
  it "should not see a size variable below a dot pattern" (fun () ->
      rejects ~options:unguarded
        (size ^ thunk
       ^ {|data D : Size → Set where
  c : D ∞
  d : ∀ {i} → D i
g : ∀ i → D i → S i
g .∞ c .force {j} = g j d
g i d .force {j} = g j d
|}
        )
        "termination checking failed for g-force";
      accepts ~options:unguarded
        (size ^ thunk
       ^ {|data D : Size → Set where
  d : ∀ {i} → D i
g : ∀ i → D i → S i
g i d .force {j} = g j d
|}
        ));
  it "should let a size successor cancel an increase" (fun () ->
      (* [j : Size< ↑ k] is below the pattern [↑ k], but only as large as
         [k]. *)
      accepts ~options:unguarded
        (successors ^ thunk
       ^ {|f : ∀ i → Nat i → S i
f .(↑ k) (zero {k}) .force {j} = f j (any j)
f .(↑ k) (suc {k} n) .force {j} = f k n
|}
        );
      rejects ~options:unguarded
        (successors ^ thunk
       ^ {|g : ∀ k → Nat (↑ k) → S (↑ k)
g k n .force {j} = g j (any (↑ j))
|})
        "termination checking failed for g-force")
