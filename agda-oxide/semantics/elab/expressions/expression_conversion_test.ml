let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  let source record rest =
    Printf.sprintf
      {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
data ⊥ : Set where
%s
postulate
  f g : R → R
  h : R → R → R
  P : R → Set
  Q : (R → R) → Set
%s|}
      record rest
  in
  let empty = "record R : Set where\n" in
  let natural = "record R : Set where\n  field value : Nat\n" in
  let opaque = "record R : Set where\n  no-eta-equality\n" in
  let accepts = accepts ~bare:true and rejects = rejects ~bare:true in
  it "should infer projections from nested pairs ending in an eta unit"
    (fun () ->
      let source ty value result =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)
record Pair (A B : Set) : Set where
  constructor _,_
  field fst : A
        snd : B
record Lift (A : Set) : Set where
  constructor lift
  field lower : A
V = Pair Nat (Pair Nat %s)
arg : Nat → Nat → V
arg x y = x , (y , %s)
apply : (f : V → Nat) → ((x y : Nat) → f (arg x y) ≡ y) →
        (x y : Nat) → f (arg x y) ≡ y
apply f p = p
test : (x y : Nat) → %s ≡ y
test = apply _ (λ x y → refl)
|}
          ty value result
      in
      accepts (source "⊤" "tt" "y");
      accepts (source "(Lift ⊤)" "lift tt" "y");
      rejects (source "(Lift ⊤)" "lift tt" "x") "!=<");
  it "should infer a binary operation over two mapped projections" (fun () ->
      let source rhs =
        {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)
record Pair (A B : Set) : Set where
  constructor _,_
  field fst : A
        snd : B
record Lift (A : Set) : Set where
  constructor lift
  field lower : A
V = Pair Nat (Pair Nat (Lift ⊤))
open Pair using (fst; snd)
module _ (g : Nat → Nat) (h : Nat → Nat → Nat) (m n : Nat) where
  postulate
    apply : (f : V → Nat) →
      ((p : V) → f (g (fst p) , (g (fst (snd p)) , lift tt)) ≡
                 h (g (fst p)) (g (fst (snd p)))) →
      f (m , (n , lift tt)) ≡ h m n
  test : |}
        ^ rhs ^ {|
  test = apply _ (λ p → refl)
|}
      in
      accepts (source "h m n ≡ h m n");
      rejects (source "h n m ≡ h m n") "!=<");
  it "should compare an opaque call with a variable at a singleton type"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K --prop --erasure #-}\n" in
      let example sort eta goal =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
data P : %s where
  yes : P
record S : Set where
%s  constructor pack
  field proof : P
record Box : Set where
  no-eta-equality
  constructor box
  field @0 content : S
opaque
  hide : S → S
  hide x = x
test : (x : S) → %s
test x = refl
|}
          sort eta goal
      in
      let nested = "box (hide x) ≡ box x" in
      accepts ~options (example "Prop" "" nested);
      accepts ~options (example "Prop" "" "box x ≡ box (hide x)");
      accepts ~options (example "Prop" "" "hide x ≡ x");
      rejects ~options (example "Prop" "  no-eta-equality\n" nested) "!=<";
      rejects ~options (example "Set" "" nested) "!=<");
  it "should recover an inferred map after comparing singleton indices"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K --prop #-}\n" in
      let example input =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Sigma using (Σ)
data S : Prop where
  pack : S
record R : Set where
  constructor box
  field p : S
data N : Set where
  z s : N
record J : Set₁ where
  field P : R → R → Set
        cong : (x y : R) → P x y → N
module _ (j : J) (x y : R) where
  open J j using (P; cong)
  T : (a b : R) → (P a b → N) → Set
  T a b f = Σ (N → P a b) (λ g → (z : P a b) → f z ≡ f (g (f z)))
  pass : {f : P x x → N} → T x x f → T x x f
  pass t = t
  test : T x x (%s) → T x y (cong x y)
  test t = pass t
|}
          input
      in
      accepts ~options (example "cong x y");
      rejects ~options (example "λ _ → s") "!=<");
  it "should compare singleton indices inside function type arguments"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K --prop #-}\n" in
      let test sort eta lhs rhs =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Sigma using (Σ)
data S : %s where
  pack : S
record R : Set where
%s  constructor box
  field p : S
module _ (x y : R) where
  test : %s → %s
  test pair = pair
|}
          sort eta lhs rhs
      in
      List.iter
        (fun (lhs, rhs) ->
          accepts ~options (test "Prop" "" lhs rhs);
          rejects ~options (test "Set" "" lhs rhs) "!=<";
          rejects ~options (test "Prop" "  no-eta-equality\n" lhs rhs) "!=<")
        [
          ("Σ (R → x ≡ x) (λ _ → R)", "Σ (R → x ≡ y) (λ _ → R)");
          ("Σ (x ≡ x) (λ _ → R → x ≡ x)", "Σ (x ≡ y) (λ _ → R → x ≡ y)");
          ("Σ (x ≡ x → R) (λ _ → R)", "Σ (x ≡ y → R) (λ _ → R)");
        ]);
  it "should compare a stuck call with a variable under a postulated family"
    (fun () ->
      let test = "test : (x : R) → P (f x) → P x\ntest x p = p\n" in
      accepts (source empty test);
      accepts (source "record R : Set where\n  field .absurdity : ⊥\n" test);
      rejects (source natural test) "!=<";
      rejects (source opaque test) "!=<");
  it "should compare stuck calls of any heads at a singleton record" (fun () ->
      let heads = "test : (x : R) → P (f x) → P (g x)\ntest x p = p\n" in
      let swapped =
        "test : (x y : R) → P (h x y) → P (h y x)\ntest x y p = p\n"
      in
      let functions = "test : Q f → Q g\ntest p = p\n" in
      let equal = "test : (x : R) → f x ≡ g x\ntest x = refl\n" in
      List.iter
        (fun test ->
          accepts (source empty test);
          rejects (source natural test) "!=<")
        [ heads; swapped; functions; equal ]);
  it "should compare such calls in the result of a function type" (fun () ->
      let test =
        "test : (x : R) → (Nat → P (f x)) → Nat → P x\ntest x p = p\n"
      in
      accepts (source empty test);
      rejects (source natural test) "!=<");
  it "should keep the family call in an inferred type" (fun () ->
      let source body =
        {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
record Full (A : Set) : Set where
  no-eta-equality
  constructor full
  field one : A ; op : A → A → A ; law : A → A
record Part (A : Set) : Set where
  no-eta-equality
  constructor part
  field one : A ; op : A → A → A
Alg = Σ Set Full
forget : {A : Set} → Full A → Part A
forget s = part (Full.one s) (Full.op s)
record IsHom {A B : Set} (M : Part A) (f : A → B) (N : Part B) : Set where
  field preserves : f (Part.one M) ≡ Part.one N
Hom : Alg → Alg → Set
Hom M N = Σ (fst M → fst N) λ f → IsHom (forget (snd M)) f (forget (snd N))
postulate
  source-point : (A B : Alg) → Hom A B → fst A
  same : {A : Set} → A → A
module _ {X : Set} (σ : X → Alg) (x y z : X)
         (c : (x y : X) → Σ (Hom (σ x) (σ y)) λ _ → X) where
|}
        ^ body
      in
      (* [forget] drops the law, so only the call tells which algebra it is. *)
      let options = "{-# OPTIONS --cubical --lossy-unification #-}\n" in
      let accepts body =
        Source_cases.accepts ~options ~bare:true (source body)
      in
      accepts
        "  h = c y x .fst\n  u : fst (σ y)\n  u = source-point (σ y) _ h\n";
      accepts
        "  h = same (c y x .fst)\n\
        \  u : fst (σ y)\n\
        \  u = source-point (σ y) _ h\n";
      accepts
        "  u : fst (σ y)\n  u = let h = c y x .fst in source-point (σ y) _ h\n";
      Source_cases.rejects ~options ~bare:true
        (source
           "  h = c y x .fst\n\
           \  u : fst (σ y)\n\
           \  u = source-point (σ y) (σ z) h\n")
        "!=")
