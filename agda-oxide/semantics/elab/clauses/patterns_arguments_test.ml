let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should distinguish an as-pattern from a shadowed constructor or synonym"
    (fun () ->
      let source name expected =
        Printf.sprintf
          {|open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
pattern z = zero
copy : Nat → Nat
copy zero = zero
copy %s@(suc n) = %s
valid : copy 1 ≡ %d
valid = refl
|}
          name name expected
      in
      let options = "{-# OPTIONS --safe -Werror #-}\n" in
      accepts ~bare:true ~options (source "whole" 1);
      List.iter
        (fun name ->
          rejects ~bare:true ~options (source name 0)
            "AsPatternShadowsConstructorOrPatternSynonym";
          accepts ~bare:true (source name 0);
          rejects ~bare:true (source name 1) "0 ≡ 0 !=< 0 ≡ 1")
        [ "zero"; "z" ]);
  it "should check private record patterns against the scrutinee's type"
    (fun () ->
      let source extra field =
        {|module Test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
module M where
  private
    record R : Set where
      constructor mk
      field num : Nat
  make : Nat → R
  make = mk
|}
        ^ extra ^ {|
read : Nat → Nat
read n with M.make n
... | record { |}
        ^ field ^ {| = k } = k
ok : read zero ≡ zero
ok = refl
|}
      in
      let other = "record Other : Set where\n  field num : Nat\n" in
      accepts ~bare:true (source "" "num");
      accepts ~bare:true (source other "num");
      rejects ~bare:true (source "" "bad") "not a field of this record";
      rejects ~bare:true (source "" "num = k ; num") "duplicate record field");
  it "should restore constructor argument order from a pattern notation"
    (fun () ->
      let declarations =
        {|module synpair where
data N : Set where z : N
data P : Set where _,_ : N → N → P
data Box : Set where
  leaf : Box
  node : Box → N → Box → Box
|}
      in
      let clauses notation =
        declarations ^ notation ^ "\nexample : Box → N\n"
      in
      let head = clauses "syntax node t x y = t , y ↦ x" in
      let leaf = "example leaf = z\n" in
      let node = "example (t , y ↦ x) = x\n" in
      accepts ~bare:true (head ^ leaf ^ node);
      accepts ~bare:true (head ^ leaf ^ "example (t , y ↦ _) = z\n");
      rejects ~bare:true (head ^ node) "incomplete pattern matching";
      rejects ~bare:true
        (head ^ leaf ^ "example (t , y ↦ {x}) = x\n")
        "a syntax hole expects an explicit pattern";
      rejects ~bare:true
        (clauses "syntax node t x y = t , x ↦ y" ^ leaf ^ node)
        "Box !=< N";
      rejects ~bare:true
        (clauses
           "mk : Box → N → Box → Box\nmk = node\nsyntax mk t x y = t , y ↦ x"
        ^ leaf ^ node)
        "only a constructor");
  it "should use the constructor reading of an operator-shaped pattern"
    (fun () ->
      let source =
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
[_,_] : Nat → Nat → Nat
[ x , y ] = x
ordinary : [ 3 , 8 ] ≡ 3
ordinary = refl
record First (A : Set) : Set where
  constructor [_]
  field .extract : A
record Second (A : Set) : Set where
  constructor [_]
  field .extract : A
|}
      in
      accepts ~bare:true
        (source
       ^ {|
drop : First (Σ Nat (λ _ → Nat)) → First Nat
drop [ x , y ] .First.extract = y
|}
        );
      rejects ~bare:true
        (source
       ^ "unknown : _ → First Nat\nunknown [ x , y ] .First.extract = y\n")
        "not a defined datatype";
      rejects ~bare:true
        (source ^ "wrong : Nat → Nat\nwrong [ x , y ] = y\nwrong _ = 0\n")
        "this clause is unreachable and was not checked");
  it "should bind fields of a constructor forced by a later pattern" (fun () ->
      let program clauses =
        "data Box : ℕ → Set where\n\
        \  pack : (x : ℕ) → Box (suc x)\n\
         f : (n : ℕ) → Box n → ℕ\n" ^ clauses
      in
      accepts
        (program "f (.suc k) (pack _) = k\nok : f 3 (pack 2) ≡ 2\nok = refl\n");
      accepts (program "f _ (pack zero) = 0\nf (.suc k) (pack _) = k\n");
      accepts
        (program "f (.suc zero) (pack _) = 0\nf (.suc (suc k)) (pack _) = k\n");
      rejects
        (program "f _ (pack zero) = 0\nf (.suc k) _ = k\n")
        "dotted constructor is not forced";
      rejects (program "f (.(suc k)) (pack _) = k\n") "not in scope";
      rejects (program "f (.suc k l) (pack _) = k\n") "too many arguments";
      rejects
        (program "f (.suc k) (pack _) = k\nbad : f 3 (pack 2) ≡ 3\nbad = refl\n")
        "!=<");
  it "should require a forced head unless record eta determines it" (fun () ->
      accepts
        "record R : Set where\n\
        \  constructor put\n\
        \  field value : ℕ\n\
         f : R → ℕ\n\
         f (.put k) = k\n";
      accepts
        "data Witness (n : ℕ) : Set where\n\
        \  pair : (x : ℕ) → n ≡ suc x → Witness n\n\
         f : {n : ℕ} → Witness n → ℕ\n\
         f {.suc x} (pair x refl) = x\n\
         ok : f (pair 2 refl) ≡ 2\n\
         ok = refl\n";
      rejects "f : ℕ → ℕ\nf zero = zero\nf (.suc k) = k\n"
        "dotted constructor is not forced";
      rejects "f : ℕ → ℕ\nf (.suc k) = k\nf zero = zero\n"
        "dotted constructor is not forced";
      rejects "copy : ℕ → ℕ\ncopy x = x\nf : ℕ → ℕ\nf (.copy x) = x\n"
        "expected a constructor")
