let accepts, rejects, cubical, interval =
  Elab_check_support_test.(accepts, rejects, cubical, interval)

let register it =
  it "should compute a partial universe transport at either end" (fun () ->
      let source direction endpoint =
        Elab_check_support_test.universe
        ^ Printf.sprintf
            {|
U : I → Set
U j = primHComp {φ = j} (λ _ _ → Nat) Nat
start : (j : I) → U j
start j = prim^glueU {φ = j} {T = λ _ _ → Nat} {A = inS Nat} (λ _ → 0) 0
up down both : I → Nat
up j = primTransp (λ i → U (primIMax j i)) i0 (start j)
down j = prim^unglueU {φ = j} {T = λ _ _ → Nat} {A = inS Nat}
           (primTransp (λ i → U (primIMax j (primINeg i))) i0 0)
both j = primTransp (λ i → U (primIMax (primIMax i j)
                         (primIMin (primINeg i) (primINeg j)))) j
           (primTransp (λ i → U (primIMax (primIMax j (primINeg j)) (primINeg i))) i0 0)
test : (j : I) → %s j ≡ %d
test j i = %d
|}
            direction endpoint endpoint
      in
      List.iter
        (fun direction ->
          Source_cases.accepts ~options:cubical ~bare:true (source direction 0);
          Source_cases.rejects ~options:cubical ~bare:true (source direction 1)
            "at the endpoint i0")
        [ "up"; "down"; "both" ]);
  it "should retain the uniform wall of a universe composition during transport"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source face =
        {|open import Agda.Primitive.Cubical renaming (primIMax to _∨_; primINeg to ~_; primHComp to hcomp; primTransp to tr)
open import Agda.Builtin.Cubical.HCompU
open import Agda.Builtin.Cubical.Path
data S : Set where
  base : S
  loop : base ≡ base
module _ (p : S ≡ S) (i : I) (x : S) where
  square : I → Set
  square j = hcomp {φ = (j ∨ ~ j) ∨ |}
        ^ face
        ^ {|} (λ k _ → p k) S
  back = tr (λ k → p (~ k)) i0 x
  middle = hcomp {φ = i ∨ ~ i} (λ _ _ → back) back
  target = primComp (λ k → p k) (λ k → λ {
      (i = i1) → tr (λ j → p ((~ j) ∨ k)) k x
    ; (i = i0) → tr (λ j → p (primIMin j k)) (~ k) middle }) middle
  test : tr square i0 x ≡ target
  test _ = target
|}
      in
      Source_cases.accepts ~options ~bare:true (source "i");
      Source_cases.rejects ~options ~bare:true (source "~ i")
        "at the endpoint i0");
  it "should transport a field through two enclosing copattern projections"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source inner outer value =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical using (I; i0; i1; primTransp)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ; fst)
record Inner (A : Set) (x : A) : Set where
  no-eta-equality%s
  field val : A
record Outer (A : Set) : Set where
  no-eta-equality%s
  field hd : A
        pack : Σ (Inner A hd) (λ _ → A)
open Outer
open Inner
module _ (A : I → Set) (x : Outer (A i0)) where
  y = primTransp (λ i → Outer (A i)) i0 x
  first : hd y ≡ primTransp A i0 (hd x)
  first i = primTransp A i0 (hd x)
  third : val (fst (pack y)) ≡ primTransp A i0 (%s)
  third i = primTransp A i0 (%s)
|}
          inner outer value value
      in
      let selected = "val (fst (pack x))" in
      let pattern = "\n  pattern" in
      Source_cases.accepts ~bare:true ~options (source "" "" selected);
      Source_cases.rejects ~bare:true ~options (source "" "" "hd x") "!=";
      Source_cases.rejects ~bare:true ~options (source pattern "" selected) "!=";
      Source_cases.rejects ~bare:true ~options (source "" pattern selected) "!=");
  it "should fill the first field when transporting a dependent second field"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source second =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} i = x

module _ {a b} (A : I → Set a) (B : (i : I) → A i → Set b)
         (p : Σ (A i0) (B i0)) (q : B i0 (fst p)) where
  fill : (i : I) → A i
  fill i = primTransp (λ j → A (primIMin i j)) (primINeg i) (fst p)
  law : snd (primTransp (λ i → Σ (A i) (B i)) i0 p)
      ≡ primTransp (λ i → B i (fill i)) i0 |}
        ^ second ^ "\n  law = refl\n"
      in
      Source_cases.accepts ~bare:true ~options (source "(snd p)");
      Source_cases.rejects ~bare:true ~options (source "q") "!=<");

  it "should project an independent function before a dependent record law"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source base =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical using (I; i0; primTransp)
open import Agda.Builtin.Cubical.Path using (_≡_)

record Maps (A : Set) : Set where
  field
    run : A → A
    law : (x : A) → run x ≡ x

test : (A : I → Set) (s r : Maps (A i0)) →
  Maps.run (primTransp (λ i → Maps (A i)) i0 r) ≡
  primTransp (λ i → A i → A i) i0 (Maps.run %s)
test A s r i = Maps.run (primTransp (λ j → Maps (A j)) i0 r)
|}
          base
      in
      Source_cases.accepts ~bare:true ~options (source "r");
      Source_cases.rejects ~bare:true ~options (source "s") "!=");
  it "should transport a named constant family with its original face and pair"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source rhs =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical using (I; primTransp)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ; snd)

constant : (A B : Set) → A → Set
constant A B _ = B

test : (A B : Set) (φ : I) (p q : Σ A (constant A B)) →
  snd (primTransp (λ _ → Σ A (constant A B)) φ p) ≡
  %s
test A B φ p q _ = primTransp (λ _ → B) φ (snd p)
|}
          rhs
      in
      Source_cases.accepts ~bare:true ~options
        (source "primTransp (λ _ → B) φ (snd p)");
      Source_cases.rejects ~bare:true ~options
        (source "primTransp (λ _ → B) φ (snd q)")
        "!=";
      Source_cases.rejects ~bare:true ~options (source "snd p") "!=");
  it "should project a transported function from a non-pattern no-eta record"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source directive base =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
record R (A : Set) : Set where
  no-eta-equality
|}
        ^ directive
        ^ {|
  field run : A → A
open R

test : (A : I → Set) (s r : R (A i0))
     → run (primTransp (λ i → R (A i)) i0 r)
     ≡ primTransp (λ i → A i → A i) i0 (run |}
        ^ base ^ {|)
test A s r i = run (primTransp (λ j → R (A j)) i0 r)
|}
      in
      Source_cases.accepts ~bare:true ~options (source "" "r");
      Source_cases.rejects ~bare:true ~options (source "" "s") "!=";
      Source_cases.rejects ~bare:true ~options (source "  pattern" "r") "!=");
  it "should project the wall and base of a universe-valued composition"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source field =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma

P : Set₁
P = Σ Set (λ _ → Set)

test : (p : P) (φ : I) →
   fst (primHComp {A = P} {φ} (λ _ _ → p) p) ≡
   primHComp {A = Set} {φ} (λ _ _ → |}
        ^ field ^ {| p) (|} ^ field
        ^ {| p)
test p φ i = primHComp {A = Set} {φ} (λ _ _ → fst p) (fst p)
|}
      in
      Source_cases.accepts ~bare:true ~options (source "fst");
      Source_cases.rejects ~bare:true ~options (source "snd") "!=");
  it "should transport an applied field independent of the enclosing record"
    (fun () ->
      let accepts, rejects = Source_cases.(accepts, rejects) in
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let record arg =
        {|
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to tr)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} i = x

record R {a b} (A : Set a) (B : A → Set b) (x y : A) : Set (a ⊔ b) where
  constructor box
  field value : B |}
        ^ arg ^ "\nopen R\n"
      in
      accepts ~bare:true ~options
        (record "x"
       ^ {|
move : ∀ {a b} (A : Set a) (B : A → Set b) (x : I → A) (z : R A B (x i0) (x i0)) →
  value (tr (λ i → R A B (x i) (x i0)) i0 z) ≡ tr (λ i → B (x i)) i0 (value z)
move A B x z = refl

nested : ∀ {a b} (A : Set a) (B : A → Set b) (x : I → A)
         (z : Σ A (λ y → R A B (x i0) y)) →
  value (snd (tr (λ i → Σ A (λ y → R A B (x i) y)) i0 z)) ≡ tr (λ i → B (x i)) i0 (value (snd z))
nested A B x z = refl
|}
        );
      rejects ~bare:true ~options
        (record "x"
       ^ {|
wrong : (A : Set) (B : A → Set) (x : A) (z : R A B x x) →
  value (tr (λ _ → R A B x x) i0 z) ≡ value z
wrong A B x z = refl
|}
        )
        "!=<";
      let wrong =
        {|
wrong : (A : Set) (B : A → Set) (x : A) (z : Σ A (λ y → R A B x y)) →
  value (snd (tr (λ _ → Σ A (λ y → R A B x y)) i0 z)) ≡ value (snd z)
wrong A B x z = refl
|}
      in
      rejects ~bare:true ~options (record "x" ^ wrong) "!=<";
      rejects ~bare:true ~options (record "y" ^ wrong) "!=<");
  it "should transport the second projection of a constant family" (fun () ->
      let accepts, rejects = Source_cases.(accepts, rejects) in
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let sigma =
        {|
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to tr)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat

refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} i = x
|}
      in
      accepts ~bare:true ~options
        (sigma
       ^ {|
move : ∀ {a b} (A : I → Set a) (B : I → Set b)
       (p : Σ (A i0) (λ _ → B i0)) →
       snd (tr (λ i → Σ (A i) (λ _ → B i)) i0 p) ≡ tr B i0 (snd p)
move A B p = refl
extent : ∀ {a b} (A : Set a) (B : Set b) (φ : I) (p : Σ A (λ _ → B)) →
         snd (tr (λ _ → Σ A (λ _ → B)) φ p) ≡ tr (λ _ → B) φ (snd p)
extent A B φ p = refl
|}
        );
      rejects ~bare:true ~options
        (sigma
       ^ {|
wrong : (A B : Set) (p : Σ A (λ _ → B)) →
        snd (tr (λ _ → Σ A (λ _ → B)) i0 p) ≡ snd p
wrong A B p = refl
|}
        )
        "!=<";
      rejects ~bare:true ~options
        (sigma
       ^ {|
wrong : (B : Nat → Set) (p : Σ Nat B) →
        snd (tr (λ _ → Σ Nat (λ x → B x)) i0 p) ≡ snd p
wrong B p = refl
|}
        )
        "!=<");
  it "should transport a Pi at separate open universe levels" (fun () ->
      let accepts, rejects = Source_cases.(accepts, rejects) in
      let source =
        {|{-# OPTIONS --cubical --safe #-}
module Demo where
open import Agda.Primitive using (Level)
open import Agda.Primitive.Cubical renaming (primTransp to tr; primINeg to ~_; primIMax to _∨_)
open import Agda.Builtin.Cubical.Path
refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} = λ _ → x

module _ (d c : Level) (A : I → Set d) (B : (i : I) → A i → Set c)
         (f : (x : A i0) → B i0 x) (u : A i1) where
  v : (i : I) → A i
  v i = tr (λ j → A (i ∨ ~ j)) i u

  law : tr (λ i → (x : A i) → B i x) i0 f u
      ≡ tr (λ i → B i (v i)) i0 (f (v i0))
  law = refl

module _ (d c : Level) (A : Set d) (B : Set c) (f : A → B) (u : A) where
  arrow : tr (λ _ → A → B) i0 f u ≡ |}
      in
      let law rhs = source ^ rhs ^ "\n  arrow = refl\n" in
      accepts ~bare:true (law "tr (λ _ → B) i0 (f (tr (λ _ → A) i0 u))");
      rejects ~bare:true (law "tr (λ _ → B) i0 (f u)") "!=<";
      rejects ~bare:true (law "f (tr (λ _ → A) i0 u)") "!=<");
  it "should preserve both level lines under a nested arrow" (fun () ->
      let law rhs =
        {|{-# OPTIONS --cubical --safe #-}
module Demo where
open import Agda.Primitive using (Level)
open import Agda.Primitive.Cubical renaming (primTransp to tr; primINeg to ~_; primIMax to _∨_)
open import Agda.Builtin.Cubical.Path
refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} = λ _ → x

module _ (d c : Level) (A : Set d) (B : Set c) (f : A → A → B) (u : A) where
  t : A
  t = tr (λ _ → A) i0 u

  law : tr (λ _ → A → A → B) i0 f u u ≡ |}
        ^ rhs ^ "\n  law = refl\n"
      in
      let accepts, rejects = Source_cases.(accepts, rejects) in
      accepts ~bare:true (law "tr (λ _ → B) i0 (f t t)");
      rejects ~bare:true (law "tr (λ _ → B) i0 (f t u)") "!=<";
      rejects ~bare:true (law "tr (λ _ → B) i0 (f u t)") "!=<";
      rejects ~bare:true (law "f t t") "!=<");
  it "should reduce transp by type former and check its side condition"
    (fun () ->
      let transport =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n\
           open import Agda.Builtin.String\n\
           open import Agda.Builtin.Char\n\
           open import Agda.Builtin.Word\n\
           open import Agda.Primitive\n\
           reflp : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡p x\n\
           reflp {x = x} = λ i → x\n\
           open import Agda.Primitive.Cubical using ()\n\
          \  renaming (primTransp to transp)\n"
      in
      let accepts_reduced body = accepts ~options:cubical (transport ^ body) in
      let rejects_reduced body fragment =
        rejects ~options:cubical (transport ^ body) fragment
      in
      rejects ~options:cubical
        (interval ^ "move = primTransp\n")
        "primTransp must be fully applied";
      accepts_reduced
        "record ⊤ : Set where\n\
         one : {A : Set} (a : A) → transp (λ _ → A) i1 a ≡p a\n\
         one a = reflp\n\
         nat : (n : ℕ) (φ : I) → transp (λ _ → ℕ) φ n ≡p n\n\
         nat n φ = reflp\n\
         three : transp (λ _ → ℕ) i0 3 ≡p 3\n\
         three = reflp\n\
         set : (A : Set) → transp (λ _ → Set) i0 A ≡p A\n\
         set A = reflp\n\
         unit : (u : ⊤) → transp (λ _ → ⊤) i0 u ≡p u\n\
         unit u = reflp\n\
         text : (s : String) (c : Char) (w : Word64) (l : Level) →\n\
        \  transp (λ _ → String) i0 s ≡p s\n\
         text s c w l = λ i → transp (λ _ → String) i0 s\n\
         char : (c : Char) → transp (λ _ → Char) i0 c ≡p c\n\
         char c = reflp\n\
         word : (w : Word64) → transp (λ _ → Word64) i0 w ≡p w\n\
         word w = reflp\n\
         level : (l : Level) → transp (λ _ → Level) i0 l ≡p l\n\
         level l = reflp\n\
         fun : (f : ℕ → Bool) (n : ℕ) → transp (λ _ → ℕ → Bool) i0 f n ≡p f n\n\
         fun f n = reflp\n\
         eta : (f : ℕ → ℕ) (i : I) → transp (λ _ → ℕ → ℕ) i f ≡p f\n\
         eta f i = reflp\n\
         along : (f : I → ℕ) (i : I) → transp (λ _ → I → ℕ) i0 f i ≡p f i\n\
         along f i = reflp\n\
         types : (f : Set → Set) (A : Set) → transp (λ _ → Set → Set) i0 f A \
         ≡p f A\n\
         types f A = reflp\n\
         lists : (f : List ℕ → ℕ) (l : List ℕ) →\n\
        \  transp (λ _ → List ℕ → ℕ) i0 f l ≡p transp (λ _ → ℕ) i0\n\
        \    (f (transp (λ _ → List ℕ) i0 l))\n\
         lists f l = reflp\n\
         postulate F : ℕ → Set\n\
         family : (f : F 1 → ℕ) (x : F 1) →\n\
        \  transp (λ _ → F 1 → ℕ) i0 f x ≡p f (transp (λ _ → F 1) i0 x)\n\
         family f x = reflp\n\
         higher : (f : (ℕ → ℕ) → ℕ) (g : ℕ → ℕ) →\n\
        \  transp (λ _ → (ℕ → ℕ) → ℕ) i0 f g ≡p f g\n\
         higher f g = reflp\n\
         points : (f : (I → ℕ) → ℕ) (g : I → ℕ) →\n\
        \  transp (λ _ → (I → ℕ) → ℕ) i0 f g ≡p f g\n\
         points f g = reflp\n\
         dependent : (P : ℕ → Set) (f : (n : ℕ) → P n) (n : ℕ) →\n\
        \  transp (λ _ → (n : ℕ) → P n) i0 f n ≡p transp (λ _ → P n) i0 (f n)\n\
         dependent P f n = reflp\n\
         backwards : (p : ℕ ≡p ℕ) (f : ℕ → ℕ) (n : ℕ) →\n\
        \  transp (λ i → p i → ℕ) i0 f n ≡p f (transp (λ i → p (~ i)) i0 n)\n\
         backwards p f n = reflp\n\
         forwards : {A B : Set} (p : A ≡p B) (f : ℕ → A) (n : ℕ) →\n\
        \  transp (λ i → ℕ → p i) i0 f n ≡p transp (λ i → p i) i0 (f n)\n\
         forwards p f n = reflp\n\
         constant : {A B : Set} (p : A ≡p B) (i : I) → A → p i\n\
         constant p i a = transp (λ j → p (i ∧ j)) (~ i) a\n\
         applied : (n : ℕ) → transp (λ _ → ℕ → ℕ) i0 (λ m → m + n) 2 ≡p 2 + n\n\
         applied n = reflp\n\
         two : transp (λ _ → ℕ → ℕ → ℕ) i0 _+_ 1 2 ≡p 3\n\
         two = reflp\n";
      let high_domain =
        {|module _ (A : I → Set₁) (B : Set) (f : A i0 → B) (u : A i1) where
  pi : transp (λ i → (x : A i) → B) i0 f u
     ≡p |}
      in
      accepts_reduced
        (high_domain
       ^ "transp (λ _ → B) i0 (f (transp (λ j → A (~ j)) i0 u))\n  pi = reflp\n"
        );
      rejects_reduced
        (high_domain ^ "f (transp (λ j → A (~ j)) i0 u)\n  pi = reflp\n")
        "!=";
      (* Transport along a variable type remains stuck, including the
         backward transport inserted at a function argument. *)
      rejects_reduced
        "stuck : {A : Set} (a : A) → transp (λ _ → A) i0 a ≡p a\n\
         stuck a = reflp\n"
        "!=";
      rejects_reduced
        "stuck : {A : Set} (f : A → ℕ) (a : A) → transp (λ _ → A → ℕ) i0 f a \
         ≡p f a\n\
         stuck f a = reflp\n"
        "!=";
      rejects_reduced
        "record R : Set where\n\
        \  field r : ℕ\n\
         stuck : (x : R) → transp (λ _ → R) i0 x ≡p x\n\
         stuck x = reflp\n"
        "!=";
      rejects_reduced
        "abstract\n\
        \  data D : Set where\n\
        \    d : D\n\
         stuck : (x : D) → transp (λ _ → D) i0 x ≡p x\n\
         stuck x = reflp\n"
        "!=";
      rejects_reduced
        "wrong : transp (λ _ → Bool) i0 true ≡p false\nwrong = reflp\n" "!=";
      rejects_reduced
        "wrong : (p : ℕ ≡p ℕ) (f : ℕ → ℕ) (n : ℕ) →\n\
        \  transp (λ i → p i → ℕ) i0 f n ≡p f (transp (λ i → p i) i0 n)\n\
         wrong p f n = reflp\n"
        "!=";
      (* The side condition: the line is constant where the formula holds. *)
      rejects_reduced
        "coerce : {A B : Set} → A ≡p B → A → B\n\
         coerce p a = transp (λ i → p i) i1 a\n"
        "p i != A of type Set";
      rejects_reduced
        "coerce : {A B : Set} (p : A ≡p B) (i : I) → A → p i\n\
         coerce p i a = transp (λ j → p (i ∧ j)) i a\n"
        "p i != A of type Set";
      accepts_reduced
        "postulate f : Bool → I\n\
         move : ℕ → ℕ\n\
         move n = transp (λ _ → ℕ) (f true ∧ f false) n\n";
      rejects_reduced
        "postulate f : Bool → I\n\
         move : {A B : Set} → A ≡p B → (i : I) → A → B\n\
         move p i = transp (λ j → p j) (f true ∨ (i ∧ ~ i))\n"
        (* As Agda 2.8.0, the line's binder is told apart from [i]. *)
        "p i₁ != A of type Set";
      (* A repeated literal is one constraint, and a contradiction ends a
         conjunction. *)
      accepts_reduced
        "move : ℕ → (i : I) → ℕ\n\
         move n i = transp (λ _ → ℕ) (i ∧ i) n\n\
         move′ : {A B : Set} → A ≡p B → (i : I) → A → B\n\
         move′ p i = transp (λ j → p j) (~ i ∧ i ∧ i)\n";
      (* No endpoints make [~ i ∧ i] hold, so nothing is compared. *)
      accepts_reduced
        "move : {A B : Set} → A ≡p B → (i : I) → A → B\n\
         move p i = transp (λ j → p j) (~ i ∧ i)\n";
      rejects_reduced
        "move : {A B : Set} → A ≡p B → A → B\nmove p = transp (λ j → p j) _\n"
        "unsupported: transp: a formula that waits for a metavariable";
      rejects_reduced
        "partial : (A : I → Set) → I → A i0 → A i1\npartial A = transp A\n"
        "transp must be fully applied");
  it "should peel one successor only across an entire composition" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source left base right =
        {|
open import Agda.Primitive.Cubical renaming (primHComp to hcomp)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
join : {x : Nat} → x ≡ x → x ≡ x → x ≡ x → x ≡ x
join p q r i = hcomp (λ { j (i = i0) → p j ; j (i = i1) → r j }) (q i)
step : {x : Nat} → x ≡ x → suc x ≡ suc x
step p i = suc (p i)
test : {x : Nat} (p q r : x ≡ x) (s : suc x ≡ suc x) (i : I)
     → join |}
        ^ left ^ " " ^ base ^ " " ^ right
        ^ {| i ≡ suc (join p q r i)
test p q r s i j = suc (join p q r i)
|}
      in
      let p, q, r = ("(step p)", "(step q)", "(step r)") in
      Source_cases.accepts ~bare:true ~options (source p q r);
      let wrong left base right =
        Source_cases.rejects ~bare:true ~options (source left base right)
          "at the endpoint i0"
      in
      (* All corners agree, including for the arbitrary loop s. *)
      wrong q q r;
      wrong p r r;
      wrong p q p;
      wrong "s" q r;
      wrong p "s" r;
      wrong p q "s");
  it "should return a literal base only when every wall reads it" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source left base right =
        {|
open import Agda.Primitive.Cubical renaming (primHComp to hcomp)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
join : {x : Nat} → x ≡ x → x ≡ x → x ≡ x → x ≡ x
join p q r i = hcomp (λ { j (i = i0) → p j ; j (i = i1) → r j }) (q i)
four : 4 ≡ 4
four _ = 4
data T : Nat → Set where
  t : (n : Nat) → T (suc n)
test : (s : 4 ≡ 4) (q : 3 ≡ 3) (i : I) → T (join |}
        ^ left ^ " " ^ base ^ " " ^ right ^ {| i)
test s q i = t _
|}
      in
      Source_cases.accepts ~bare:true ~options (source "four" "four" "four");
      (* A successor base reads each literal wall as a successor. *)
      Source_cases.accepts ~bare:true ~options
        (source "four" "(λ i → suc (q i))" "four");
      let wrong left base right =
        Source_cases.rejects ~bare:true ~options (source left base right)
          "T (suc"
      in
      wrong "s" "four" "four";
      wrong "four" "s" "four";
      wrong "four" "four" "s";
      let nested wall =
        {|
open import Agda.Primitive.Cubical renaming (primHComp to hcomp)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
test : (s : 4 ≡ 4) (i k : I)
     → hcomp (λ { j (i = i0) → 4 ; j (i = i1) → 4 ; j (k = i0) → |}
        ^ wall ^ {| }) 4 ≡ 4
test s i k _ = 4
|}
      in
      Source_cases.accepts ~bare:true ~options (nested "4");
      Source_cases.rejects ~bare:true ~options (nested "s j") "4 != ");
  it "should peel a successor from every component of any system" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let header =
        {|
open import Agda.Primitive.Cubical renaming (primHComp to hcomp)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
|}
      in
      let single wall =
        header
        ^ {|test : {x : Nat} (p q : x ≡ x) (s : suc x ≡ suc x) (i : I)
     → hcomp (λ { j (i = i0) → |}
        ^ wall
        ^ {| }) (suc (q i))
     ≡ suc (hcomp (λ { j (i = i0) → p j }) (q i))
test p q s i j = suc (hcomp (λ { j (i = i0) → p j }) (q i))
|}
      in
      Source_cases.accepts ~bare:true ~options (single "suc (p j)");
      Source_cases.rejects ~bare:true ~options (single "s j") "suc (primHComp";
      let three wall =
        header
        ^ {|test : {x : Nat} (s : suc x ≡ suc x) (i k : I)
     → hcomp (λ { j (i = i0) → suc x ; j (i = i1) → |}
        ^ wall
        ^ {| ; j (k = i0) → suc x }) (suc x)
     ≡ suc (hcomp (λ { j (i = i0) → x ; j (i = i1) → x ; j (k = i0) → x }) x)
test {x} s i k j =
  suc (hcomp (λ { j (i = i0) → x ; j (i = i1) → x ; j (k = i0) → x }) x)
|}
      in
      Source_cases.accepts ~bare:true ~options (three "suc x");
      Source_cases.rejects ~bare:true ~options (three "s j") "s j");
  it "should transport a dependent field along its recursive predecessor"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let prelude =
        {|
module test where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (i0; primINeg; primTransp)
module _ (A : Set) where
  data D : Set
  data Good (x : A) : D → Set
  data D where
    nil : D
    cons : (x : A) (xs : D) → Good x xs → D
  data Good x where
    empty : Good x nil
tr : D Nat → D Nat
tr = primTransp (λ _ → D Nat) i0
headD : D Nat → Nat
headD nil = 0
headD (cons x _ _) = x
|}
      in
      let shape proof =
        {|
shape : (x : Nat) (xs : D Nat) (p q : Good Nat x xs)
  → tr (cons x xs p) ≡ cons x (tr xs)
      (primTransp (λ i → Good Nat x (primTransp (λ _ → D Nat) (primINeg i) xs)) i0 |}
        ^ proof ^ ")\nshape x xs p q i = tr (cons x xs p)\n"
      in
      Source_cases.accepts ~bare:true ~options
        (prelude ^ shape "p"
       ^ "test : headD (tr (cons 2 nil empty)) ≡ 2\ntest i = 2\n");
      let reject body endpoint =
        Source_cases.rejects ~bare:true ~options (prelude ^ body)
          ("at the endpoint " ^ endpoint)
      in
      reject (shape "q") "i1";
      reject "wrong : headD (tr (cons 2 nil empty)) ≡ 0\nwrong i = 0\n" "i0";
      reject
        {|
drop : (x : Nat) (xs : D Nat) (p : Good Nat x xs) → tr (cons x xs p) ≡ cons x xs p
drop x xs p i = cons x xs p
|}
        "i0")
