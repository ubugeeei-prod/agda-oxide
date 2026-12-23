let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer a pattern lambda proof after a later field fixes its inputs"
    (fun () ->
      let source proof =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)

prove : Nat → (n : Nat) → suc n ≡ suc n
prove _ n = refl

T : Set₁
T = Σ Set λ A → A
pair : T
pair = Nat , zero

record Section : Set₁ where
  field
    A : Set
    f : A → Nat
    a : A
    law : Nat → f a ≡ f a
    fixed : (A , a) ≡ pair

test : Section
test = record
  { A = _
  ; f = λ { zero → 1 ; (suc n) → 2 }
  ; a = _
  ; law = λ { _ → %s }
  ; fixed = refl
  }
|}
          proof
      in
      accepts ~bare:true (source "prove zero _");
      rejects ~bare:true (source "prove zero 3") "!=<";
      rejects ~bare:true (source "prove _ _") "unsolved metavariable");
  it "should infer branch levels when comparing a pattern family" (fun () ->
      let source ?(domain = "(Σ (↑ _ ⊤) λ _ → Set)") level proof =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Primitive using (Level; _⊔_; lzero; lsuc)
private variable a : Level
record ↑ ℓ (A : Set a) : Set (a ⊔ ℓ) where
  constructor lift
  field lower : A
T : Set₁
T = Σ (↑ (lsuc lzero) ⊤) λ _ → Set
M : Set₁
M = Σ T λ { (_ , A) → ↑ (lsuc lzero) A → ↑ (lsuc lzero) A → ↑ (lsuc lzero) A }
law : M ≡ Σ %s λ { (_ , A) → ↑ %s A → ↑ _ A → ↑ _ A }
law = %s
|}
          domain level proof
      in
      accepts ~bare:true (source "_" "refl");
      accepts ~bare:true (source ~domain:"T" "_" "refl");
      rejects ~bare:true (source "lzero" "refl")
        "lambda conflicts with the expected result";
      rejects ~bare:true (source "_" "_") "unsolved metavariable";
      rejects ~bare:true
        (source "_" "refl"
       ^ {|
K : Set₁ → Set
K _ = ⊤
unresolved : K (Σ T λ { (_ , A) → ↑ _ A → ↑ (lsuc lzero) A })
unresolved = Agda.Builtin.Unit.tt
|}
        )
        "unsolved metavariable");
  it "should let the enclosing call determine a pattern lambda's instance"
    (fun () ->
      let source extra call =
        {|{-# OPTIONS --erasure #-}
module cvbase where
data N : Set where z : N
data _≡_ (x : N) : N → Set where refl : x ≡ x
data Erase (A : Set) : Set where hide : @0 A → Erase A
postulate ifEqual : ∀ {B : Set} (x y : N) → (@0 {{x ≡ y}} → B) → B → B
data T (A : Set) : Set where t : A → T A
data U (A : Set) : Set where u : A → U A
record Monad (M : Set → Set) : Set₁ where
  field ret : {A : Set} → A → M A
open Monad {{...}} using (ret)
instance
  mt : Monad T
  mt .ret = t
|}
        ^ extra
        ^ {|  mu : Monad U
  mu .ret = u
postulate fail : ∀ {A} → T A
f : (x y : N) → T (Erase (x ≡ y))
f x y = ifEqual x y (λ where {{refl}} → |}
        ^ call ^ ") fail\n"
      in
      let same = "  mt' : Monad T\n  mt' .ret = t\n" in
      let body = "ret (hide refl)" in
      accepts ~bare:true (source "" body);
      accepts ~bare:true (source same "ret {M = T} (hide refl)");
      accepts ~bare:true (source "  mt' : Monad T\n  mt' = mt\n" body);
      rejects ~bare:true (source same body) "Resolve instance argument";
      rejects ~bare:true (source "" "ret z") "No instance of type Monad";
      rejects ~bare:true (source "" "ret _") "unsolved metavariable");
  it "should let a pending constructor select the type of case branches"
    (fun () ->
      let source =
        {|
module test where
data B : Set where
  yes no : B
data V : Set where
  wrap : B → V
data W : Set where
  wrap : B → W
data R : Set where
  step : B → V → R
data S : Set where
  step : B → W → S

app : {A : Set} {P : A → Set} → ((x : A) → P x) → (x : A) → P x
app f x = f x

case : {A B : Set} → A → (A → B) → B
case x f = f x
|}
      in
      let body result scrutinee last =
        source ^ "test : B → " ^ result ^ "\ntest x = app (step x) (case "
        ^ scrutinee ^ " λ where\n  yes → wrap yes" ^ last ^ ")\n"
      in
      let branch result term = body result "x" ("\n  no → " ^ term) in
      accepts ~bare:true (branch "R" "wrap no");
      accepts ~bare:true (branch "S" "wrap no");
      rejects ~bare:true (branch "R" "wrap (V.wrap no)") "V !=< B";
      rejects ~bare:true (branch "R" "W.wrap no") "V → R !=< W → R";
      rejects ~bare:true (branch "R" "wrap _") "unsolved metavariable";
      rejects ~bare:true (body "R" "x" "") "incomplete pattern matching";
      rejects ~bare:true
        (body "R" "yes" "\n  no → wrap no")
        "ambiguous constructor";
      rejects ~bare:true (branch "_" "wrap no") "ambiguous constructor")
