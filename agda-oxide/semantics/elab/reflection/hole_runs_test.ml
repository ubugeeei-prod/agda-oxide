let accepts, rejects = Source_cases.(accepts, rejects)
let header = Metaprograms_sources_test.header

(* Omitted arguments of functions, constructors, fields and local names. *)
let tactics =
  {|
{-# OPTIONS --erasure #-}
module test where
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Unit
open import Agda.Builtin.Reflection
open import Agda.Builtin.Sigma
data ⊥ : Set where

defaultTo : ℕ → Term → TC ⊤
defaultTo n h = unify h (lit (nat n))

three : {@(tactic defaultTo 3) n : ℕ} → ℕ
three {n} = n
three-ok : three ≡ 3
three-ok = refl
given : three {4} ≡ 4
given = refl

double : (x : ℕ) {@(tactic defaultTo x) y : ℕ} → ℕ
double x {y} = x + y
double-ok : double 4 ≡ 8
double-ok = refl

explicit : (@(tactic defaultTo 1) n : ℕ) → ℕ
explicit n = n
explicit-ok : explicit 2 ≡ 2
explicit-ok = refl

record Pair : Set where
  constructor mkPair
  field
    first : ℕ
    @(tactic defaultTo first) {second} : ℕ
open Pair
copied : mkPair 3 ≡ mkPair 3 {3}
copied = refl
built : second (record { first = 5 }) ≡ 5
built = refl
byCopattern : Pair
byCopattern .first = 6
byCopattern-ok : second byCopattern ≡ 6
byCopattern-ok = refl

len : {A : Set} → List A → ℕ
len [] = 0
len (_ ∷ xs) = suc (len xs)

count : Term → TC ⊤
count h = bindTC getContext λ Γ → unify h (lit (nat (len Γ)))

sized : {@(tactic count) n : ℕ} → ℕ
sized {n} = n
inside : ℕ → ℕ → ℕ
inside a zero = sized
inside a (suc b) = sized
inside-ok : inside 1 0 ≡ 1
inside-ok = refl
inside-ok2 : inside 1 1 ≡ 2
inside-ok2 = refl


pattern vArg x = arg (arg-info visible (modality relevant quantity-ω)) x
infixr 0 _$_
_$_ : {a b : Set} → (a → b) → a → b
f $ x = f x
refute : ℕ → Term
refute i = def (quote _$_)
  (vArg (pat-lam (absurd-clause [] (vArg (absurd 0) ∷ []) ∷ []) [])
   ∷ vArg (var i []) ∷ [])
try : ℕ → Term → TC ⊤
try zero _ = typeError (strErr "no empty variable" ∷ [])
try (suc n) h = catchTC (unify h (refute n)) (try n h)
impossible : Term → TC ⊤
impossible h = bindTC getContext λ Γ → try (len Γ) h
error : {A : Set} {@0 @(tactic impossible) i : ⊥} → A
error {i = ()}

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A
IsJust : {A : Set} → Maybe A → Set
IsJust nothing = ⊥
IsJust (just _) = ⊤
fromJust : {A : Set} (x : Maybe A) → @0 {IsJust x} → A
fromJust nothing = error
fromJust (just x) = x
skip : ℕ → @0 ⊥ → ℕ
skip n b = error
|}

let register it =
  it "should run the tactics of omitted arguments as pinned Agda does"
    (fun () ->
      accepts ~bare:true tactics;
      (* Agda 2.8.0 fails the same way. *)
      rejects ~bare:true
        (tactics ^ "\nnone : ℕ → ℕ\nnone n = error\n")
        "no empty variable";
      (* Agda reflects the unreduced types of the context; agx withholds
         them. *)
      rejects ~bare:true
        (tactics
       ^ "\n\
          isNat : Term → ℕ\n\
          isNat (def (quote ℕ) []) = 1\n\
          isNat _ = 2\n\
          firstType : Term → TC ⊤\n\
          firstType h = bindTC getContext λ where\n\
         \  ((_ , arg _ t) ∷ _) → unify h (lit (nat (isNat t)))\n\
         \  [] → unify h (lit (nat 0))\n\
          typed : {@(tactic firstType) n : ℕ} → ℕ\n\
          typed {n} = n\n\
          x : ℕ → ℕ\n\
          x b = typed\n")
        "unsupported: a metaprogram that inspects a withheld reflection";
      rejects ~bare:true
        (tactics
       ^ "\n\
          shown : Term → TC ⊤\n\
          shown h = bindTC getContext λ where\n\
         \  ((_ , arg _ t) ∷ _) → typeError (termErr t ∷ [])\n\
         \  [] → unify h (lit (nat 0))\n\
          typed : {@(tactic shown) n : ℕ} → ℕ\n\
          typed {n} = n\n\
          x : ℕ → ℕ\n\
          x b = typed\n")
        "unsupported: an error that shows a term once a reflection is withheld";
      ());
  it "should refuse tactics where Agda does not run them" (fun () ->
      let header =
        header ^ "d : ℕ → Term → TC ⊤\nd n h = unify h (lit (nat n))\n"
      in
      rejects
        (header ^ "f : {n : ℕ} → ℕ\nf = λ {@(tactic d 1) n} → n\n")
        "The @tactic attribute is not allowed here";
      accepts (header ^ "f : ℕ → ℕ\nf = λ (@(tactic d 1) n) → n\n");
      rejects
        (header ^ "data D {@(tactic d 1) n : ℕ} : Set where\n")
        "The @tactic attribute is not allowed here";
      accepts (header ^ "data D (@(tactic d 1) n : ℕ) : Set where\n");
      rejects (header ^ "bad : {@(tactic 3) n : ℕ} → ℕ\nbad {n} = n\n") "!=<";
      rejects
        (header ^ "f : .{@(tactic d 1) n : ℕ} → ℕ\nf = 2\n")
        "unsupported: a tactic on an irrelevant argument";
      rejects
        (header ^ "@(tactic d 1) f : ℕ\nf = 1\n")
        "unsupported: a tactic attribute outside a record's fields";
      rejects
        (header ^ "postulate\n  @(tactic d 1) f : ℕ\n")
        "unsupported: a tactic attribute outside a record's fields";
      rejects
        (header ^ "mutual\n  @(tactic d 1) f : ℕ\n  f = 1\n")
        "unsupported: a tactic attribute outside a record's fields";
      rejects
        (header ^ "data D : Set where\n  @(tactic d 1) c : D\n")
        "unsupported: a tactic attribute outside a record's fields";
      rejects
        (header
       ^ "three : {@(tactic d 3) n : ℕ} → ℕ\n\
          three {n} = n\n\
          x : three ≡ 4\n\
          x = refl\n")
        "!=")
