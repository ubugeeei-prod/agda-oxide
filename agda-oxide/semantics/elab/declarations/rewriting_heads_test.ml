let accepts, rejects = Source_cases.(accepts, rejects)
let rewriting = Rewriting_sources_test.rewriting

let register it =
  it "should resume a partial function waiting on a rewrite pattern" (fun () ->
      let source result =
        Printf.sprintf
          {|module test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

select : Nat → Nat → Nat
select n zero = n
select n (suc k) = k

postulate at-zero : select zero ≡ (λ { zero → zero ; (suc k) → k })
{-# REWRITE at-zero #-}

abstract
  hidden : Nat
  hidden = 1

partial : Nat → Nat
partial = select hidden

first : partial zero ≡ hidden
first = refl

test : (n : Nat) → partial (suc n) ≡ %s
test n = refl
|}
          result
      in
      accepts ~bare:true ~options:rewriting (source "n");
      rejects ~bare:true ~options:rewriting (source "suc n") "!=<");
  it "should use both written endpoints of a fully forwarded rewrite relation"
    (fun () ->
      let source relation function_ endpoint =
        Printf.sprintf
          {|
module test where
open import Agda.Primitive
open import Agda.Builtin.Nat
module _ {ℓ : Level} {A : Set ℓ} where
  data Id (x : A) : A → Set ℓ where
    refl : Id x x
  _≈_ : A → A → Set ℓ
  x ≈ y = Id %s
{-# BUILTIN EQUALITY Id #-}
{-# BUILTIN REWRITE _≈_ #-}
%s
postulate
  step : (x : Nat) → f x ≈ x
{-# REWRITE step #-}
test : (x : Nat) → f x ≈ %s
test x = refl
|}
          relation function_ endpoint
      in
      let axiom = "postulate f : Nat → Nat" in
      let reject = rejects ~bare:true ~options:rewriting in
      accepts ~bare:true ~options:rewriting (source "x y" axiom "x");
      reject (source "x y" axiom "suc x") "!=<";
      reject (source "y x" axiom "x") "whose relation is computed";
      reject (source "x y" "f : Nat → Nat\nf x = suc x" "x") "!=<");
  it "should refute a return head behind nested rigid splits" (fun () ->
      let source result =
        {|open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
postulate
  ret : Nat → Nat
  run : Nat → (Nat → Nat) → Nat
  beta : (n : Nat) (f : Nat → Nat) → run (ret n) f ≡ f n
  eta : (n : Nat) → run n ret ≡ n
{-# REWRITE beta eta #-}
branch : Nat → Nat
branch zero = ret zero
branch (suc n) = n
fold : (Nat → Nat) → Nat → Nat → Nat
fold g zero b = b
fold g (suc n) b = g n
test : (m n : Nat) → run (ret 1) (λ _ → branch (fold suc m 0 * n)) ≡
  |}
        ^ result ^ "\ntest m n = refl\n"
      in
      accepts ~bare:true ~options:rewriting (source "branch (fold suc m 0 * n)");
      rejects ~bare:true ~options:rewriting (source "ret 1") "!=<");
  it "should recover a field parameter through the matched receiver" (fun () ->
      let options = "{-# OPTIONS --rewriting --guardedness #-}\n" in
      let source rule result =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
record Stream (i : Nat) : Set where
  coinductive
  field hd : Nat
        tl : Stream i
postulate
  delay : (i n : Nat) → Stream i → Stream i
  head : %s
{-# REWRITE head #-}
test : (i n : Nat) (s : Stream i) → Stream.hd (delay i n s) ≡ %s
test i n s = refl
|}
          rule result
      in
      let general =
        "(i n : Nat) (s : Stream i) → Stream.hd (delay i n s) ≡ i"
      in
      accepts ~bare:true ~options (source general "i");
      rejects ~bare:true ~options (source general "n") "!=<";
      let fixed = "(n : Nat) (s : Stream 0) → Stream.hd (delay 0 n s) ≡ n" in
      rejects ~bare:true ~options (source fixed "n") "projection-like");
  it "should retain the module argument of a projected postulate" (fun () ->
      let options = "{-# OPTIONS --rewriting --guardedness #-}\n" in
      let source argument =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
record Stream : Set where
  coinductive
  field hd : Nat
        tl : Stream
module M (i : Nat) where
  postulate delay : Nat → Stream → Stream
open M zero
postulate head : (n : Nat) (s : Stream) → Stream.hd (delay n s) ≡ n
{-# REWRITE head #-}
test : (n : Nat) (s : Stream) → Stream.hd (M.delay %s n s) ≡ n
test n s = refl
|}
          argument
      in
      accepts ~bare:true ~options (source "zero");
      rejects ~bare:true ~options (source "1") "!=<");
  it "should reject a projected rule whose receiver reduces to another head"
    (fun () ->
      rejects ~bare:true ~options:"{-# OPTIONS --rewriting --guardedness #-}\n"
        {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
record Stream : Set where
  coinductive
  field
    hd : Nat
    tl : Stream
postulate delay : Nat → Stream → Stream
alias : Nat → Stream → Stream
alias n s = delay n s
postulate head : (n : Nat) (s : Stream) → Stream.hd (alias n s) ≡ n
{-# REWRITE head #-}
test : (n : Nat) (s : Stream) → Stream.hd (delay n s) ≡ n
test n s = refl
|}
        "!=<");
  it "should rewrite a projected postulate at its closed record argument"
    (fun () ->
      let options = "{-# OPTIONS --rewriting --guardedness #-}\n" in
      let source receiver result =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
record Stream : Set where
  coinductive
  field
    hd : Nat
    tl : Stream
record Cost : Set where
  constructor mk
  field pay : Nat → Nat
cost : Cost
cost = mk (λ x → suc x)
postulate
  delay : Cost → Nat → Stream → Stream
  head : (n : Nat) (s : Stream) → Stream.hd (delay cost n s) ≡ n
{-# REWRITE head #-}
test : (n : Nat) (s : Stream) → Stream.hd (%s) ≡ %s
test n s = refl
|}
          receiver result
      in
      accepts ~bare:true ~options (source "delay cost n s" "n");
      rejects ~bare:true ~options (source "delay cost n s" "suc n") "!=<";
      rejects ~bare:true ~options (source "delay (mk (λ x → x)) n s" "n") "!=<";
      rejects ~bare:true ~options (source "s" "n") "!=<");
  it "should rule out a projection when another argument is split" (fun () ->
      accepts ~bare:true ~options:rewriting
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Equality.Rewrite

data D (n : Nat) : Set where
  d : D n

pick : (n : Nat) → D n → Nat → Nat
pick n x zero = n
pick n x (suc i) = n

rule : (n : Nat) (x : D n) (i : Nat) → pick n x i ≡ n
rule n x zero = refl
rule n x (suc i) = refl
{-# REWRITE rule #-}

test : (n : Nat) (x : D n) (i : Nat) → pick n x i ≡ n
test n x i = refl
|});
  it "should match a partial function splitting on its next argument" (fun () ->
      let source =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Equality.Rewrite

cons : Nat → (Nat → Nat) → Nat → Nat
cons x xs zero = x
cons x xs (suc i) = xs i

postulate
  read : (Nat → Nat) → Nat
  first : ∀ x xs → read (cons x xs) ≡ x
{-# REWRITE first #-}

test : ∀ x xs → read (cons x xs) ≡ x
test x xs = refl
|}
      in
      accepts ~bare:true ~options:rewriting source;
      rejects ~bare:true ~options:rewriting
        (source
       ^ "wrong : ∀ x xs → read (cons x xs) ≡ suc x\nwrong x xs = refl\n")
        "!=<");
  it "should keep indexed arguments in a directly recursive rewrite head"
    (fun () ->
      let source clause result =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
data D (i : Nat) : Set where
  leaf : D i
  step : D i → D i
f : (i : Nat) → D i → D i
f i leaf = leaf
f i (step x) = %s
postulate r : (i : Nat) (x : D i) → f i x ≡ x
{-# REWRITE r #-}
check : (i : Nat) (x : D i) → f i x ≡ %s
check i x = refl
|}
          clause result
      in
      let recursive = source "step (f i x)" in
      accepts ~bare:true ~options:rewriting (recursive "x");
      let reject = rejects ~bare:true ~options:rewriting in
      reject (recursive "step x") "!=<";
      reject (source "f i (step x)" "x") "termination";
      reject (source "step x" "x") "projection-like");
  it "should admit a rule whose function domain uses a type alias" (fun () ->
      accepts ~bare:true ~options:rewriting
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Equality.Rewrite

Family : Set → Set
Family A = Nat → A

abstract
  read : (A : Set) → Family A → A
  read A f = f zero

abstract
  read-zero : (A : Set) (f : Family A) → read A f ≡ f zero
  read-zero A f = refl
{-# REWRITE read-zero #-}

test : (f : Nat → Nat) → read Nat f ≡ f zero
test f = refl
|})
