let accepts, rejects = Source_cases.(accepts, rejects)
let pair = Copatterns_sources_test.pair

let register it =
  it "should use only completed projections of a lazy record" (fun () ->
      let options = "{-# OPTIONS --safe --postfix-projections #-}\n" in
      let source field clauses =
        {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
record Inner : Set where
  no-eta-equality
  field first second : Bool
open Inner
record Outer : Set where
  field
    inner : Inner
    proof : inner .|}
        ^ field ^ {| ≡ true
open Outer
test : Outer
|} ^ clauses
      in
      let interleaved a b =
        "test .inner .first = " ^ a
        ^ "\ntest .proof = refl\ntest .inner .second = " ^ b ^ "\n"
      in
      let accept clauses =
        accepts ~bare:true ~options (source "first" clauses)
      in
      let reject field clauses =
        rejects ~bare:true ~options (source field clauses)
      in
      let valid = interleaved "true" "true" in
      accept valid;
      accept (interleaved "true" "test .inner .first");
      reject "second" valid "unsolved constraint";
      reject "first"
        (interleaved "test .inner .second" "true")
        "unsolved constraint";
      reject "first" (interleaved "false" "true") "!=<";
      reject "first" (interleaved "true" "refl") "!=<";
      reject "first"
        (interleaved "true" "test .inner .second")
        "termination checking failed";
      reject "first" "test .inner .first = true\ntest .proof = refl\n"
        "incomplete pattern matching";
      reject "first"
        "test .inner .second = true\n\
         test .proof = refl\n\
         test .inner .first = true\n"
        "unsolved constraint");
  it "should expose an earlier carrier without skipping its later value"
    (fun () ->
      let source value =
        {|{-# OPTIONS --safe --postfix-projections #-}
module Earlier where
open import Agda.Builtin.Bool using (Bool; true; false)
record Inner : Set₁ where
  no-eta-equality
  field
    A : Set
    a : A
open Inner
record Outer : Set₁ where
  field
    inner : Inner
    witness : inner .A
open Outer
test : Outer
test .inner .A = Bool
test .witness = true
test .inner .a = |}
        ^ value ^ "\n"
      in
      accepts ~bare:true (source "false");
      rejects ~bare:true (source "Bool") "!=<");
  let guarded = "{-# OPTIONS --guardedness #-}\n" in
  let stream =
    {|
record Stream (A : Set) : Set where
  coinductive
  field
    hd : A
    tl : Stream A
open Stream
|}
  in
  it "should infer a projection from a later field and recheck all laws"
    (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let law equation body extra =
        {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat

record Op : Set where
  field identity : Nat → Nat
open Op

Pair = Σ Nat (λ _ → Nat)

record Law (z : Pair) : Set where
  field
    app : Pair → Pair → Nat
    law : (x : Pair) → |}
        ^ equation ^ "\n"
        ^ (if extra then "    other : (x : Pair) → app x z ≡ snd x\n" else "")
        ^ {|
open Law
test : (op : Op) (s : Pair) → Law (identity op (fst s) , identity op (snd s))
test op s .app x y = |}
        ^ body ^ "\ntest op s .law x = refl\n"
        ^ if extra then "test op s .other x = refl\n" else ""
      in
      let left = "app x z ≡ fst x" in
      accepts ~bare:true ~options (law left "_" false);
      accepts ~bare:true ~options (law "app z x ≡ snd x" "_" false);
      rejects ~bare:true ~options (law left "snd x" false) "!=<";
      rejects ~bare:true ~options (law left "_" true) "!=<";
      rejects ~bare:true ~options
        (law "app x x ≡ fst x" "_" false)
        "unsolved metavariable";
      rejects ~bare:true ~options
        (law "fst x ≡ fst x" "_" false)
        "unsolved metavariable");
  it "should infer a local copattern lambda with a leading path variable"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe --guardedness #-}\n" in
      let path body =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
record R : Set where
  coinductive
  field force : Bool
open R
r : R
force r = true
rebuild : r ≡ r → r ≡ r
rebuild x = p
  where p = λ where i .force → |}
        ^ body ^ "\n"
      in
      accepts ~bare:true ~options (path "force (x i)");
      rejects ~bare:true ~options (path "false") "at the endpoint i0";
      rejects ~bare:true ~options (path "r") "!=<");
  it "should check coinductive path endpoints in each with clause" (fun () ->
      let options = "{-# OPTIONS --cubical --safe --guardedness #-}\n" in
      let path recursive last =
        {|
open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
data Step (A : Set) : Set where
  done : Step A
  next : A → Step A
record R : Set where
  coinductive
  field force : Step R
open R
pred : R → Step R → R
pred x done = x
pred x (next y) = y
pass : R → R
pass x = x
lift : (r s : R) → force r ≡ force s → r ≡ s
lift r s p i .force with force r | force s
... | done | done = done
... | next x | next y = next (|}
        ^ recursive ^ ")\n... | next x | done = p i\n" ^ last
      in
      let recursive = "lift x y (λ j → force (pred x (p j))) i" in
      let last = "... | done | next y = p i\n" in
      accepts ~bare:true ~options
        (path recursive last
       ^ {|
empty : R
force empty = done
compute : (i : I) → force (lift empty empty (λ _ → done) i) ≡ done
compute i = λ _ → done
|}
        );
      rejects ~bare:true ~options
        (path "lift y y (λ _ → force y) i" last)
        "at the endpoint i0";
      rejects ~bare:true ~options
        (path "lift x x (λ _ → force x) i" last)
        "at the endpoint i1";
      rejects ~bare:true ~options (path recursive "")
        "incomplete pattern matching";
      rejects ~bare:true ~options
        (path ("pass (" ^ recursive ^ ")") last)
        "termination checking failed");
  it "should check split field clauses at both projected path endpoints"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let line last flag =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
record R : Set where
  field
    value : Bool → Bool
    flag : Bool
open R
line : (r s : R) (p : r ≡ s) → r ≡ s
value (line r s p i) false = value (p i) false
|}
        ^ last ^ "flag (line r s p i) = " ^ flag ^ "\n"
      in
      let branch rhs = "value (line r s p i) true = " ^ rhs ^ "\n" in
      let correct = branch "value (p i) true" and sibling = "flag (p i)" in
      accepts ~bare:true ~options (line correct sibling);
      rejects ~bare:true ~options
        (line (branch "value s true") sibling)
        "at the endpoint i0";
      rejects ~bare:true ~options
        (line (branch "value r true") sibling)
        "at the endpoint i1";
      rejects ~bare:true ~options
        (line (branch "value (p i) false") sibling)
        "at the endpoint i0";
      rejects ~bare:true ~options (line correct "flag r") "at the endpoint i1";
      rejects ~bare:true ~options (line "" sibling)
        "incomplete pattern matching");
  it "should still check adjacent fields after a projected with" (fun () ->
      let options = "{-# OPTIONS --cubical --safe --guardedness #-}\n" in
      let path rhs =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
record R : Set where
  coinductive
  field first second : Bool
open R
line : (r : R) → r ≡ r
line r i .first with first r
... | true = true
... | false = false
line r i .second = |}
        ^ rhs ^ "\n"
      in
      accepts ~bare:true ~options (path "second r");
      rejects ~bare:true ~options (path "first r") "at the endpoint i0");
  it "should check coinductive path faces after guardedness" (fun () ->
      let options = "{-# OPTIONS --cubical --safe --guardedness #-}\n" in
      let path left right clauses =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

record Stream : Set where
  coinductive
  constructor cons
  field
    hd : Nat
    tl : Stream
open Stream

eta : (s : Stream) → |}
        ^ left ^ " ≡ " ^ right ^ "\n" ^ clauses
      in
      let cons = "cons (hd s) (tl s)" in
      let fields = "hd (eta s i) = hd s\ntl (eta s i) = tl s\n" in
      accepts ~bare:true ~options (path cons "s" fields);
      accepts ~bare:true ~options
        (path cons "s" "eta s i .hd = s .hd\neta s i .tl = s .tl\n");
      rejects ~bare:true ~options
        (path "cons zero (tl s)" "s" fields)
        "at the endpoint i0";
      rejects ~bare:true ~options
        (path cons "cons zero (tl s)" fields)
        "at the endpoint i1";
      rejects ~bare:true ~options
        (path "cons (hd s) s" "s" fields)
        "at the endpoint i0";
      rejects ~bare:true ~options
        (path cons "s" "hd (eta s i) = hd s\ntl (eta s i) = tl (eta s i)\n")
        "termination checking failed";
      let recursive = "hd (eta s i) = hd s\ntl (eta s i) = eta (tl s) i\n" in
      accepts ~bare:true ~options (path "s" "s" recursive);
      rejects ~bare:true ~options
        (path "s" "cons zero (tl s)" recursive)
        "at the endpoint i1";
      rejects ~bare:true ~options
        (path "s" "s" "hd (eta s i) = hd s\ntl (eta s i) = eta s i\n")
        "at the endpoint i0";
      let local head =
        path "s" "s"
          ("eta s = loop s\n\
           \  where\n\
           \  loop : (t : Stream) → t ≡ t\n\
           \  hd (loop t i) = " ^ head ^ "\n  tl (loop t i) = loop (tl t) i\n")
      in
      accepts ~bare:true ~options (local "hd t");
      rejects ~bare:true ~options (local "zero") "at the endpoint i0";
      accepts ~bare:true ~options
        (path "s" "s"
           (recursive
          ^ {|
square : {s t : Stream} (p : s ≡ t) → p ≡ p
hd (square p i j) = hd (p j)
tl (square p i j) = square (λ k → tl (p k)) i j
|}
           )));
  it "should ensure that a value without eta unfolds only when projected"
    (fun () ->
      accepts ~options:guarded
        (stream
       ^ {|
repeat : {A : Set} → A → Stream A
hd (repeat a) = a
tl (repeat a) = repeat a
a : hd (tl (repeat 3)) ≡ 3
a = refl
b : tl (repeat 3) ≡ repeat 3
b = refl
|}
        );
      (* Without eta a definition by projections is not its constructor
         applied to its fields. *)
      rejects
        {|
record Wrap : Set where
  no-eta-equality
  constructor wrap
  field unwrap : ℕ
open Wrap
w : ℕ → Wrap
unwrap (w n) = n
a : unwrap (w 2) ≡ 2
a = refl
b : w 2 ≡ wrap 2
b = refl
|}
        "!=");
  it "should ensure that only a call under a copattern is guarded" (fun () ->
      rejects
        (stream ^ "ones : Stream ℕ\nhd ones = 1\ntl ones = ones\n")
        "termination checking failed for ones-tl";
      (* The call must not be projected again or passed to a function. *)
      List.iter
        (fun clause ->
          rejects ~options:guarded
            (stream
           ^ "id : {A : Set} → A → A\n\
              id x = x\n\
              bad : ℕ → Stream ℕ\n\
              hd (bad n) = n\n" ^ clause)
            "termination checking failed for bad-tl")
        [ "tl (bad n) = tl (bad n)\n"; "tl (bad n) = id (bad n)\n" ];
      (* A projection that does not return the record does not guard. *)
      rejects ~options:guarded
        {|
record R : Set where
  coinductive
  field
    a : ℕ
    b : R
open R
f : ℕ → R
a (f n) = a (f n)
b (f n) = f n
|}
        "termination checking failed for f-a";
      accepts ~options:guarded
        (stream
       ^ {|
mutual
  f : ℕ → Stream ℕ
  hd (f n) = n
  tl (f n) = g n
  g : ℕ → Stream ℕ
  g n = f (suc n)
|}
        ));
  it "should ensure that a pattern-matching lambda can define by copatterns"
    (fun () ->
      accepts ~options:guarded
        (pair ^ stream
       ^ {|
p : ℕ × Bool
p = λ where
  .fst → 1
  .snd → true
a : p ≡ (1 , true)
a = refl
from : ℕ → Stream ℕ
from n = λ where
  .hd → n
  .tl → from (suc n)
b : hd (tl (from 3)) ≡ 4
b = refl
|}
        );
      rejects ~options:guarded
        (stream
       ^ "bad : ℕ → Stream ℕ\nbad n = λ where\n  .hd → n\n  .tl → tl (bad n)\n"
        )
        "termination checking failed for bad");
  it "should ensure that no clause matches on a coinductive record" (fun () ->
      rejects ~options:guarded
        (stream ^ "f : Stream ℕ → ℕ\nf record { hd = h ; tl = t } = h\n")
        "pattern matching on coinductive types is not allowed");
  it "should reject an ellipsis among copattern clauses without a with"
    (fun () ->
      let pair =
        "record P : Set where\n  field\n    fst : ℕ\n    snd : ℕ\nopen P\n"
      in
      rejects
        (pair ^ "p : P\n... | x = 0\np .fst = 0\np .snd = 1\n")
        "an ellipsis needs a preceding with clause";
      rejects
        (pair ^ "p : P\np .fst = 0\n... | x = 0\np .snd = 1\n")
        "an ellipsis needs a preceding with clause");
  it "should ensure that a copattern can project a closed operator" (fun () ->
      accepts ~options:guarded
        (stream ^ "⟦_⟧ : ℕ → Stream ℕ\nhd ⟦ n ⟧ = n\ntl ⟦ n ⟧ = ⟦ suc n ⟧\n"))

(* Generated with-abstractions and copattern definitions, compared with
   pinned Agda 2.8.0 for coverage. *)
