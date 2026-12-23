let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  let options = Copatterns_sources_test.safe in
  it "should align a named implicit before splitting a trailing field argument"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source first second =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
record R : Set where
  constructor mk
  field
    f : Bool → Nat
    g : Nat
open R using (f; g)
test : {A : Nat} → Nat → Nat → R
|}
        ^ first ^ "\n" ^ second
        ^ {|
g (test {A = a} zero n) = a
test (suc m) n = mk (λ _ → n) m
|}
      in
      let first = "f (test zero n) false = n" in
      let second = "f (test {A = a} zero n) true = a" in
      accepts ~bare:true ~options (source first second);
      accepts ~bare:true ~options
        (source "f (test {A = a} zero n) false = a" "f (test zero n) true = n");
      rejects ~bare:true ~options (source first "")
        "incomplete pattern matching";
      rejects ~bare:true ~options
        (source "f (test zero n) false = a" second)
        "not in scope: a");
  it "should align several named implicits across nested projections" (fun () ->
      let source first second =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
Pair : Set
Pair = Σ Nat (λ _ → Nat)
test : {A B : Nat} → Nat → Σ Nat (λ _ → Nat → Pair)
fst (test {A = a} {B = b} zero) = a
snd (test {A = a} {B = b} zero) m = b , m
|}
        ^ first ^ "\n" ^ second ^ "\n"
      in
      let first =
        {|fst (test {A = a} {B = b} (suc n)) = a
fst (snd (test {A = a} {B = b} (suc n)) m) = b|}
      in
      let last rhs = "snd (snd (test (suc n)) m) = " ^ rhs in
      accepts ~bare:true ~options (source first (last "n"));
      accepts ~bare:true ~options
        (source first "snd (snd (test {A = a} (suc n)) m) = a");
      accepts ~bare:true ~options
        (source {|fst (test (suc n)) = n
fst (snd (test (suc n)) m) = m|}
           "snd (snd (test {A = a} {B = b} (suc n)) m) = a");
      let rejects_name name =
        rejects ~bare:true ~options
          (source first (last name))
          "no clause defines the field snd"
      in
      rejects_name "a";
      rejects_name "b";
      rejects ~bare:true ~options (source first "")
        "no clause defines the field snd");
  it "should share a written implicit pattern without capturing another field"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source ?(outer = "") first second =
        {|
open import Agda.Builtin.Nat
record R (A : Set) : Set where
  constructor mk
  field f g : A → A
|}
        ^ outer
        ^ {|
test : {A : Set} → Nat → R A
test zero = mk (λ x → x) (λ x → x)
R.f (test |}
        ^ first ^ "\nR.g (test " ^ second ^ "\n"
      in
      let plain = "(suc n)) = λ x → x" in
      let named = "{A = A} (suc n)) = λ (x : A) → x" in
      let unbound = "(suc n)) = λ (x : A) → x" in
      accepts ~bare:true ~options (source plain named);
      accepts ~bare:true ~options (source named plain);
      accepts ~bare:true ~options
        (source plain "{A = B} (suc n)) = λ (x : B) → x");
      rejects ~bare:true ~options
        (source plain "{B = A} (suc n)) = λ (x : A) → x")
        "unexpected hidden argument pattern";
      rejects ~bare:true ~options (source unbound named) "not in scope: A";
      let local = {|(suc n)) = ident
  where
  ident : A → A
  ident x = x|} in
      rejects ~bare:true ~options (source local named) "not in scope: A";
      rejects ~bare:true ~options (source named local)
        "no clause defines the field g";
      rejects ~bare:true ~options
        (source ~outer:"A : Set\nA = Nat\n" unbound named)
        "Nat !=< A";
      rejects ~bare:true ~options
        (source plain "{A = A} (suc n)) = λ (x : A) → zero")
        "Nat !=< A")
