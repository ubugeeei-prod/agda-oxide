let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer a projected selector's discriminant" (fun () ->
      let source branches =
        {|
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
Pair = Σ ℕ (λ _ → ℕ)
pick : Pair → Pair → ℕ → Pair
|}
        ^ branches
        ^ {|
example : (a b : Pair) (n : ℕ) → fst (pick a b _) ≡ fst (pick a b n)
example a b n = refl
|}
      in
      accepts (source "pick a b zero = a\npick a b (suc n) = b");
      rejects
        (source "pick a b zero = zero , zero\npick a b (suc n) = n , n")
        "unsolved metavariable");
  it "should infer arguments of stuck calls through the same projected field"
    (fun () ->
      let options =
        "{-# OPTIONS --safe --without-K --lossy-unification #-}\n"
      in
      let source lhs rhs proof =
        {|
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
split : ℕ → ℕ → Σ ℕ (λ a → a ≡ a)
split zero y = y , refl
split (suc x) zero = x , refl
split (suc x) (suc y) = split x y
example : (n m : ℕ) → split |}
        ^ lhs ^ " .fst ≡ split " ^ rhs ^ " .fst\nexample n m = " ^ proof ^ "\n"
      in
      let direct = source "_ _" "n m" "refl" in
      accepts ~options direct;
      accepts ~options (source "n m" "_ _" "refl");
      accepts ~options (source "n m" "n m" "split _ _ .snd");
      rejects direct "unsolved metavariable";
      rejects ~options (source "_ zero" "n m" "refl") "unsolved metavariable";
      rejects ~options (source "_ _" "n m" "zero") "!=");
  it "should index exposed holes without expanding a rigid partial call twice"
    (fun () ->
      let example argument =
        {|{-# OPTIONS --safe --cubical --lossy-unification #-}
module Relay where
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat using (Nat; suc; zero)
data Tree : Set where
  leaf : Tree
  node : Tree → Tree → Tree
grow : Nat → Tree → Tree
grow zero x = x
grow (suc n) x = node (grow n x) (grow n x)
left : Tree → Tree → Tree
left t _ = t
relay : Tree → Tree → Tree
relay t = left t
data Box : (Tree → Tree) → Set where
  box : (t : Tree → Tree) → Box t
take : {t : Tree → Tree} → Box t → Nat
take _ = zero
example : Tree → Nat
example x = take (box (|}
        ^ argument ^ "))\n"
      in
      let source = Source.of_string (example "relay (grow 9 x)") in
      let check eval_mode =
        let run max_steps =
          Check.run ~eval_mode ~max_steps ~path:"Relay.agda" source
        in
        (match run 2250 with
        | Ok checked -> Test.assert_eq ~expected:10 (Check.declarations checked)
        | Error diagnostic -> Test.failf "%s" diagnostic.message);
        match run 2249 with
        | Error diagnostic ->
            Test.assert_eq ~expected:Check.Resource diagnostic.kind
        | Ok _ -> Test.fail "the solution must still be checked"
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ];
      rejects ~bare:true (example "left _") "unsolved metavariable";
      rejects ~bare:true (example "(λ z → z) _") "unsolved metavariable";
      rejects ~bare:true (example "relay zero") "Nat !=< Tree");
  it "should prune a neutral argument using a partially applied map's image"
    (fun () ->
      let program image point =
        {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
cong : ∀ {x y : Nat} (f : Nat → Nat) → x ≡ y → f x ≡ f y
cong f refl = refl
block : Nat → Nat → Nat
block zero n = n
block (suc x) n = block x n
act : Nat → (Nat → Nat) → Nat
act zero f = f zero
act (suc n) f = act n f
lift : (Nat → Nat) → Nat → Nat
lift f zero = zero
lift f (suc x) = f x
map : Nat → (Nat → Nat) → Nat → Nat
map n f x = |}
        ^ image
        ^ {|
test : (n t : Nat) (f : Nat → Nat) →
  block (act t (lift (map n f))) (|}
        ^ point ^ {|) ≡
  block (act t (lift (map n f))) (|} ^ point
        ^ {|)
test n t f = cong (λ z → block (act t (lift _)) z) refl
|}
      in
      let constant = "block (f x) (f x)" and neutral = "block n (f n)" in
      accepts ~bare:true (program constant neutral);
      rejects ~bare:true
        (program "block (f x) n" neutral)
        "unsolved metavariable";
      rejects ~bare:true (program constant "suc n") "unsolved metavariable");
  it "should use a partial constructor's result to check supplied field erasure"
    (fun () ->
      let source erasure domain expected test =
        {|{-# OPTIONS --erasure #-}
module test where
data N : Set where z : N
record Key (A : Set) : Set where
  constructor key
  field |}
        ^ erasure ^ "tag : A\n"
        ^ "data D (A : Set) : Set where\n  mk : Key N → " ^ domain ^ " → D A\n"
        ^ "postulate\n  @0 secret : N\n  F : (" ^ expected ^ " → D N) → N\n"
        ^ {|data P (@0 n : N) : Set where
  reveal : N → P n
postulate witness : (n : N) → P n
|}
        ^ test
      in
      let global = "example : P (F (mk (key secret)))\nexample = witness _\n" in
      let local =
        "example : (@0 n : N) → P (F (mk (key n)))\nexample n = witness _\n"
      in
      accepts ~bare:true (source "@0 " "A" "N" global);
      accepts ~bare:true (source "@0 " "A" "N" local);
      accepts ~bare:true (source "@0 " "N → A" "N → N" global);
      accepts ~bare:true (source "@0 " "@0 A" "@0 N" global);
      rejects ~bare:true (source "" "A" "N" global) "erasure constraint";
      rejects ~bare:true (source "" "A" "N" local) "unsolved metavariable";
      rejects ~bare:true (source "@0 " "{x : A}" "N" global) "!=<";
      rejects ~bare:true (source "@0 " "A" "Key N" global) "!=<");
  it "should inherit erasure along a nested record solution" (fun () ->
      let source index =
        {|{-# OPTIONS --erasure #-}
module test where
data N : Set where z : N
record Inner : Set where
  constructor inner
  field
    val : N
    @0 proof : N
record Key : Set where
  constructor key
  field
    @0 tag : N
    payload : Inner
postulate F : Key → N
data P (@0 n : N) : Set where p : P n
data Box : Set where
  pack : {k : Key} → P |}
        ^ index ^ " → Box\n"
      in
      let copy arg =
        "copy : Box → Box\ncopy (pack v) = (λ f → f " ^ arg ^ ") pack\n"
      in
      let indexed = source "(F k)" in
      accepts ~bare:true (indexed ^ copy "v");
      rejects ~bare:true (indexed ^ copy "z") "!=<";
      rejects ~bare:true (source "z" ^ copy "v") "unsolved metavariable";
      rejects ~bare:true
        (indexed
       ^ {|
data Src : Set where
  src : {@0 k : Key} → P (F k) → Src
copy : Src → Box
copy (src v) = (λ f → f v) pack
|}
        )
        "unsolved metavariable");
  it "should check a definition again once a later use solves its signature"
    (fun () ->
      (* As [Reflection.AST.Term.lit-injective]: [lit] is an overloaded
         constructor, so the signature leaves the type of [x] and both sides
         open, and matching [refl] is stuck. Upstream postpones checking the
         definition. The forward declared [_≟_] keeps the mutual block open
         until its clause uses [lit-injective] at [Lit], and the definition
         is then checked. Without that block, or without such a use before
         it ends, the definition stays stuck. *)
      let prefix =
        {|
data Lit : Set where
  nat : ℕ → Lit

data Sort : Set where
  lit : ℕ → Sort

data Term : Set where
  lit : Lit → Term
  sort : Sort → Term

data Dec (A : Set) : Set where
  yes : A → Dec A
  no : (A → ℕ) → Dec A

map′ : {A B : Set} → (A → B) → (B → A) → Dec A → Dec B
map′ f g (yes a) = yes (f a)
map′ f g (no h) = no (λ b → h (g b))

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

postulate _≟-Lit_ : (l l′ : Lit) → Dec (l ≡ l′)
|}
      and injective =
        {|
lit-injective : ∀ {x y} → lit x ≡ lit y → x ≡ y
lit-injective refl = refl
|}
      and decide =
        {|
lit l ≟ lit l′ = map′ (cong lit) lit-injective (l ≟-Lit l′)
_ ≟ _ = no (λ _ → 0)
|}
      and declaration = "\n_≟_ : (t u : Term) → Dec (t ≡ u)\n" in
      accepts (prefix ^ declaration ^ injective ^ decide);
      (* Another forward declaration keeps the block open after [_≟_]:
         the definition is checked once its signature is solved, and a
         declaration that solves nothing leaves it waiting. *)
      accepts
        (prefix ^ declaration ^ "\nother : ℕ\n" ^ injective
       ^ "\nunrelated : ℕ\nunrelated = 0\n" ^ decide ^ "\nother = 1\n");
      List.iter
        (fun source -> rejects source "cannot decide whether the constructor")
        [
          prefix ^ injective ^ declaration ^ decide;
          (* The block ends without a use that solves the signature. *)
          prefix ^ declaration ^ injective
          ^ "\nlit l ≟ lit l′ = no (λ _ → 1)\n_ ≟ _ = no (λ _ → 0)\n";
          prefix ^ injective
          ^ "\n\
             use : (l l′ : Lit) → lit l ≡ lit l′ → l ≡ l′\n\
             use l l′ p = lit-injective p\n";
        ];
      (* The clauses are checked again in the scope they are written in:
         a name that is declared, or opened, later in the block stays out
         of them, as upstream rejects both with NotInScope. *)
      let stuck =
        {|
lit-injective : ∀ {x y} → lit x ≡ lit y → x ≡ y
lit-injective refl = later
|}
      and later = "later : {A : Set} {x : A} → x ≡ x\nlater = refl\n" in
      List.iter
        (fun source -> rejects source "not in scope: later")
        [
          prefix ^ declaration ^ stuck ^ later ^ decide;
          prefix
          ^ "\n\
             module M where\n\
            \  later : {A : Set} {x : A} → x ≡ x\n\
            \  later = refl\n" ^ declaration ^ stuck ^ "\nopen M\n" ^ decide;
        ]);
  it "should infer sibling projections through two motive arguments" (fun () ->
      let source eta left right =
        {|
open import Agda.Builtin.Nat
module M (R : Nat → Nat → Set) (choose : (n m : Nat) → R n m) where
  record Pair : Set where
|}
        ^ eta
        ^ {|
    field fst snd : Nat
  open Pair
  apply : {P : Nat → Nat → Set} → ((x y : Nat) → P x y) → (x y : Nat) → P x y
  apply f x y = f x y
  infer : (x y : Pair) → R (|}
        ^ left ^ ") (" ^ right
        ^ {|)
  infer x y = apply (λ _ _ → choose _ _) (snd x) (snd y)
|}
      in
      accepts (source "" "fst x" "fst y");
      accepts (source "" "fst y" "fst x");
      rejects (source "" "snd x" "fst y") "unsolved metavariable";
      rejects
        (source "    no-eta-equality" "fst x" "fst y")
        "unsolved metavariable");
  it "should prune only unused nested fields from a binary motive" (fun () ->
      let source eta left right =
        {|
open import Agda.Builtin.Nat
record Pair (A B : Set) : Set where
|}
        ^ eta
        ^ {|
  field fst : A
        snd : B
open Pair
module M (R : Nat → Nat → Set) (choose : (n m : Nat) → R n m) where
  apply : {P : Nat → Nat → Set} → ((x y : Nat) → P x y) → (x y : Nat) → P x y
  apply f x y = f x y
  D = Pair Nat (Pair Nat Nat)
  infer : (x y : D) → R (|}
        ^ left ^ " + fst y) (suc (" ^ right
        ^ {| (snd y)))
  infer x y = apply (λ _ _ → choose _ _) (snd (snd x)) (snd (snd y))
|}
      in
      accepts (source "" "fst x" "fst");
      rejects (source "" "snd (snd x)" "fst") "unsolved metavariable";
      rejects (source "" "fst x" "snd") "unsolved metavariable";
      rejects (source "  no-eta-equality" "fst x" "fst") "unsolved metavariable");
  it "should check nested field use on both sides of a function type" (fun () ->
      let source index =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
Pair = Σ Set (λ _ → Σ Set (λ _ → Set))
module M (R : Set → Set) (choose : (A : Set) → R A) where
  apply : {P : Set → Set} → ((x : Set) → P x) → (x : Set) → P x
  apply f x = f x
  infer : (x : Pair) → R (|}
        ^ index ^ {|)
  infer x = apply (λ _ → choose _) (snd (snd x))
|}
      in
      accepts (source "fst x → Nat");
      accepts (source "Nat → fst (snd x)");
      rejects (source "snd (snd x) → Nat") "unsolved metavariable";
      rejects (source "Nat → snd (snd x)") "unsolved metavariable")
