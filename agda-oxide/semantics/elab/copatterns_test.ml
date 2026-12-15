let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "copatterns" @@ fun it ->
  it "should infer a hidden tag from the preceding field in each branch"
    (fun () ->
      let source left right =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

data Choice : Set where
  left : Nat → Choice
  right : Bool → Choice

data Tag (b : Bool) (A : Set) : Set where
  tag : A → Tag b A

Family : Bool → Set
Family true = Tag false Nat
Family false = Tag true Bool

pack : Choice → Σ Bool Family
%s
fst (pack (right b)) = false
snd (pack (right b)) = tag %s

first : (n : Nat) → pack (left n) ≡ (true , tag n)
first n = refl
second : (b : Bool) → pack (right b) ≡ (false , tag b)
second b = refl
|}
          left right
      in
      let first = "fst (pack (left x)) = true" in
      let second x = "snd (pack (left x)) = tag " ^ x in
      let branch x = first ^ "\n" ^ second x in
      accepts ~bare:true (source (branch "x") "b");
      rejects ~bare:true (source (branch "true") "b") "Bool !=< Nat";
      rejects ~bare:true (source (branch "x") "zero") "Nat !=< Bool";
      rejects ~bare:true (source (branch "(suc x)") "b") "!=<";
      rejects ~bare:true (source first "b") "incomplete pattern matching";
      rejects ~bare:true
        (source (second "x" ^ "\n" ^ first) "b")
        "unsolved metavariable");
  it "should keep a field's family calls for lossy unification" (fun () ->
      (* As [Cubical.Categories.DistLatticeSheaf.Base]: under lossy
         unification [isMor ?cc1 ?cc2 x] meets [isMor cc cc0 x] in the
         field type, and only their arguments fix the hidden indices. *)
      let source ~lossy clauses =
        (if lossy then "{-# OPTIONS --lossy-unification #-}\n" else "")
        ^ {|module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Sigma using (Σ)
postulate
  H V : Set
  op : H → H → H
record Cone (c : H) : Set where
  field out : V → H
open Cone
isMor : {c1 c2 : H} (cc1 : Cone c1) (cc2 : Cone c2) → H → Set
isMor cc1 cc2 f = (v : V) → op f (out cc2 v) ≡ out cc1 v
postulate
  lemma : {c1 c2 : H} (cc1 : Cone c1) (cc2 : Cone c2) (f : H) →
          isMor cc1 cc2 f → Set
  use : {B : H → Set} → ((x : H) → B x → Set) → Σ H B → Set
record Box (A : Set) : Set₁ where
  field item : A → Set
open Box
P : (c c0 : H) (cc : Cone c) (cc0 : Cone c0) → Nat →
    Box (Σ H (λ f → isMor cc cc0 f))
|}
        ^ clauses
      in
      let copatterns = "item (P c c0 cc cc0 n) = use (lemma _ _)\n" in
      (* A clause that splits first checks the copatterns in a pattern
         lambda. *)
      let mixed =
        "item (P c c0 cc cc0 zero) = use (lemma _ _)\n\
         P c c0 cc cc0 (suc n) = P c c0 cc cc0 n\n"
      in
      accepts ~bare:true (source ~lossy:true copatterns);
      accepts ~bare:true (source ~lossy:true mixed);
      rejects ~bare:true
        (source ~lossy:false copatterns)
        "unsolved metavariable";
      rejects ~bare:true (source ~lossy:false mixed) "unsolved metavariable");
  it "should split a computed record family before checking its projections"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(target = "P") ?(key = "k") ?(leaf = "h m") branches =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat)

data Tree : Set where
  tip : Nat → Tree
  fork : Tree → Tree

P : Tree → Set
P (tip n) = Σ Nat (λ _ → Nat → Nat)
P (fork t) = Σ Nat (λ _ → Nat → P t)

Q : Tree → Set
Q (tip n) = Nat
Q (fork t) = P (fork t)

raise : (t : Tree) → P t → %s t
raise (tip n) (%s , h) .fst = %s
raise (tip n) (_ , h) .snd m = %s
%s|}
          target key key leaf branches
      in
      let first = "raise (fork t) (k , h) .fst = k\n" in
      let both = first ^ "raise (fork t) (_ , h) .snd m = raise t (h m)\n" in
      let reject source = rejects ~bare:true ~options source in
      accepts ~bare:true ~options (source both);
      reject (source "") "no clause covers";
      reject (source first) "no clause defines the field snd";
      reject (source ~target:"Q" both) "is not a record type";
      reject (source ~key:"n" both) "a shadowed variable";
      reject (source ~leaf:"h" both) "Nat → Nat !=< Nat";
      reject (source ~leaf:"_" both) "unsolved metavariable";
      reject
        (source
           (first
          ^ "raise (fork t) (k , h) .snd m = snd (raise (fork t) (k , h)) m\n"))
        "termination checking failed");
  let computed_cell =
    {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
record Pair : Set where
  constructor pair
  field first second : Nat
open Pair using (first; second)
|}
  in
  it "should split hidden and instance patterns before projecting" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(binder = "{k : Nat}") ?(leaf = "k") ?(zero = "Empty")
          ?(base = "") pattern proof =
        computed_cell
        ^ Printf.sprintf
            {|
data Empty : Set where
Index : Nat → Set
Index zero = %s
Index (suc n) = Nat
Cell : (k : Nat) → Index k → Set
%sCell (suc k) x = Pair
tab : %s → (x : Index k) → Cell k x
first (tab %s x) = %s
second (tab %s x) = x
%s|}
            zero base binder pattern leaf pattern proof
      in
      let proof arg =
        "red : tab " ^ arg ^ " (suc zero) ≡ pair zero (suc zero)\nred = refl\n"
      in
      let arg = "{suc k}" and instance = "{{suc k}}" in
      let check = accepts ~bare:true ~options in
      let reject source = rejects ~bare:true ~options source in
      check (source arg (proof "{suc zero}"));
      check (source "{k = suc k}" (proof "{suc zero}"));
      check (source ~binder:"{{k : Nat}}" instance (proof "{{suc zero}}"));
      reject (source "{j = suc k}" "") "unexpected hidden argument pattern";
      reject (source instance "") "unexpected hidden argument pattern";
      reject
        (source ~zero:"Nat" ~base:"Cell zero x = Pair\n" arg "")
        "no clause covers";
      reject
        (source ~leaf:"first (tab {suc k} x)" arg "")
        "termination checking failed for tab");
  it "should find a proper split beneath an eta record pattern" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(pat = "refl") second =
        computed_cell
        ^ Printf.sprintf
            {|
record Witness : Set where
  constructor pack
  field value : Nat
        proof : value ≡ zero
Cell : Witness → Set
Cell (pack x refl) = Pair
tab : (x : Witness) → Cell x
first (tab (pack x %s)) = x
%s|}
            pat second
      in
      let field = "second (tab (pack x refl)) = suc x\n" in
      let proof =
        "red : tab (pack zero refl) ≡ pair zero (suc zero)\nred = refl\n"
      in
      accepts ~bare:true ~options (source (field ^ proof));
      rejects ~bare:true ~options (source "")
        "no clause defines the field second";
      rejects ~bare:true ~options
        (source ~pat:"p" "second (tab (pack x p)) = suc x\n")
        "is not a record type";
      rejects ~bare:true ~options
        (source "second (tab (pack x refl)) = suc _\n")
        "unsolved metavariable");
  it "should group mixed copatterns on matching operator patterns" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(extra = "") second =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
data Choice : Set where
  [_] : Nat → Choice
|}
        ^ extra
        ^ {|
  none : Choice

pair : Nat → Choice → Σ Nat (λ _ → Nat)
fst (pair n [ x ]) = x
|}
        ^ second
        ^ {|
pair n none = n , n
point : ∀ n x → pair n [ x ] ≡ (x , n)
point n x = refl
|}
      in
      accepts ~bare:true ~options (source "snd (pair n [ x ]) = n");
      rejects ~bare:true ~options (source "") "no clause defines the field snd";
      rejects ~bare:true ~options (source "snd (pair n [ x ]) = x") "!=<";
      rejects ~bare:true ~options
        (source "snd (pair n [ snd ]) = n")
        "a mixed projection clause in this form";
      rejects ~bare:true ~options
        (source ~extra:"  ⟨_⟩ : Nat → Choice" "snd (pair n ⟨ x ⟩) = n")
        "no clause defines the field snd");
  let pair =
    {|
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open _×_
|}
  in

  let sigma =
    {|
record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    π₁ : A
    π₂ : B π₁
open Σ
T : Bool → Set
T true = ℕ
T false = Bool
|}
  in

  let irrelevant =
    {|
record Irr (A : Set) : Set where
  constructor [_]
  field .irr : A
open Irr
|}
  in

  let options = "{-# OPTIONS --safe #-}\n" in
  let box =
    {|
record Box : Set where
  field run : ℕ → ℕ
        other : ℕ
open Box
|}
  in
  it "should distinguish supplied, inferred and missing record fields"
    (fun () ->
      let source clauses =
        {|
record Evidence : Set where
  field
    value : ℕ
    {{flag}} : Bool
open Evidence
instance
  fallback : Bool
  fallback = false

given : Evidence
|}
        ^ clauses
      in
      accepts
        (source
           "given .value = 1\n\
            given .flag = true\n\
            explicit : flag given ≡ true\n\
            explicit = refl\n");
      accepts
        (source
           "given .value = 1\ninferred : flag given ≡ false\ninferred = refl\n");
      rejects (source "given .flag = true\n") "no clause defines the field";
      rejects (source "given .value = 1\ngiven .flag = 0\n") "!=<");
  it "should compare shared arguments used by a sibling copattern" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source other argument endpoint =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
record Pack : Set where
  field
    run : Bool → Nat
    other : Nat
open Pack
skip : Nat → Nat
skip _ = zero
build : Nat → Pack
build n .run true = zero
build n .run false = 1
build n .other = %s
refl : {x : Nat} → x ≡ x
refl {x} i = x
goal : (n : Nat) (x : Bool) → run (build n) x ≡ run (build %s) x
goal n x = refl {run (build %s) x}
|}
          other endpoint argument
      in
      accepts ~options ~bare:true (source "n" "_" "n");
      let reject program = rejects ~options ~bare:true program in
      reject (source "n" "n" "1") "!=<";
      reject (source "zero" "_" "n") "unsolved metavariable";
      reject (source "skip n" "_" "n") "unsolved metavariable");
  it "should respect source order across interleaved field helpers" (fun () ->
      accepts ~options
        (box
       ^ {|
box : Box
box .run zero = answer module Field where
  answer = 5
box .other = Field.answer
box .run (suc x) = Field.answer
test : other box ≡ 5
test = refl
|}
        );
      rejects ~options
        (box
       ^ {|
box : Box
box .run zero = 0
box .other = Field.answer 3
box .run (suc n) = answer module Field where
  answer : ℕ
  answer = 5
|}
        )
        "not in scope: Field.answer");
  it "should publish projected modules with their enclosing visibility"
    (fun () ->
      accepts ~options
        {|
record Box : Set where
  field run : ℕ → ℕ
open Box
module Outer where
  box : ℕ → Box
  box n .run x = answer module Field where
    answer : ℕ
    answer = n + x

byName : Outer.Field.answer 3 2 ≡ 5
byName = refl
|};
      rejects ~options
        (box
       ^ {|
module Outer where
  private
    box : ℕ → Box
    box n .run x = answer module Field where
      answer : ℕ
      answer = n + x
    box n .other = Field.answer n 3
bad : Outer.Field.answer 1 2 ≡ 3
bad = refl
|}
        )
        "not in scope: Outer.Field.answer";
      accepts ~options
        (box
       ^ {|
module Outer where
  private
    box : Box
    box .run n = answer module _ where
      answer = suc n
    box .other = answer 2
test : Outer.answer 3 ≡ 4
test = refl
|}
        ));
  it "should carry pattern arguments through nested field modules" (fun () ->
      accepts ~options
        (box
       ^ {|
module Outer where
  box : ℕ → Box
  box n .run x = run inner x module Field where
    inner : Box
    inner .run y = answer module Nested where
      answer : ℕ
      answer = n + x + y
    inner .other = Nested.answer 0
  box n .other = Field.Nested.answer n 2 3
result : Outer.Field.Nested.answer 1 2 3 ≡ 6
result = refl
helper : other (Outer.box 1) ≡ 6
helper = refl
|}
        );
      accepts ~options
        (box
       ^ {|
record Wrapper : Set where
  field unbox : Box
open Wrapper
wrap : Wrapper
wrap .unbox .run n = answer module Field where
  answer : ℕ
  answer = suc n
wrap .unbox .other = Field.answer 2
test : Field.answer 3 ≡ 4
test = refl
|}
        ));
  it "should keep a module out of its own clause and reject duplicates"
    (fun () ->
      rejects ~options
        (box
       ^ {|
box : Box
box .run x = Field.answer module Field where
  answer = x
box .other = 3
|}
        )
        "not in scope: Field.answer";
      rejects ~options
        (box
       ^ {|
box : Box
box .run x = answer module Field where
  answer = x
box .other = helper module Field where
  helper = 5
|}
        )
        "duplicate definition of module Field");
  it "should check recursion inside field modules and through their parent"
    (fun () ->
      accepts ~options
        (box
       ^ {|
box : Box
box .run n = count n module Field where
  count : ℕ → ℕ
  count zero = 0
  count (suc x) = suc (count x)
box .other = Field.count 0 3
test : other box ≡ 3
test = refl
|}
        );
      rejects ~options
        (box
       ^ {|
box : Box
box .run n = count n module Field where
  count : ℕ → ℕ
  count x = count x
box .other = 0
|}
        )
        "termination checking failed for count";
      rejects ~options
        (box
       ^ {|
box : Box
box .run n = loop module Field where
  loop : ℕ
  loop = run box n
box .other = 5
|}
        )
        "termination checking failed for box");
  let getter = {|
record Box : Set where
  field get : ℕ
open Box
|} in
  it "should count hidden as-patterns before projection by their braces"
    (fun () ->
      let program binders lhs zero use =
        getter ^ "f : " ^ binders ^ " → ℕ → Box\n" ^ "f " ^ lhs
        ^ " .get = whole + x\n" ^ "f " ^ zero ^ " x .get = x\n" ^ "ok : get (f "
        ^ use ^ " 2) ≡ 5\nok = refl\n"
      in
      let implicit lhs = program "{n : ℕ}" lhs "{zero}" "{3}" in
      accepts ~options (implicit "whole@{suc n} x");
      accepts ~options (implicit "whole@{n = suc n} x");
      accepts ~options
        (program "{{n : ℕ}}" "whole@{{suc n}} x" "{{zero}}" "{{3}}");
      rejects ~options
        (getter
       ^ {|
f : {n : ℕ} → ℕ → Box
f whole@{suc n} .get = whole
f {zero} x .get = x
|}
        )
        "but 0 are matched here";
      rejects ~options (implicit "whole@{suc n} x y") "but 2 are matched here";
      accepts ~options
        (getter
       ^ {|
f : ℕ → Box
f whole@(suc n) .get = whole
f zero .get = zero
ok : get (f 3) ≡ 3
ok = refl
|}
        ));
  it "should check dotted hidden indices before projection" (fun () ->
      let program dot =
        getter
        ^ {|
data Tag : ℕ → Set where
  tag : (x : ℕ) → Tag (suc x)
f : {n : ℕ} → Tag n → Box
f .{n = |}
        ^ dot ^ {|} (tag x) .get = x
ok : get (f (tag 4)) ≡ 4
ok = refl
|}
      in
      accepts ~options (program "suc x");
      rejects ~options (program "zero") "forced to be suc x");
  it "should resolve an infix copattern by the result record" (fun () ->
      let select body =
        {|
record Left : Set where
  field _∙_ : ℕ → ℕ
record Right : Set where
  field _∙_ : Bool → Bool
open Left
open Right
select : ℕ → Left
select n ∙ m = |}
        ^ body ^ "\n"
      in
      accepts (select "n" ^ "ok : (select 2 ∙ 4) ≡ 2\nok = refl\n");
      rejects (select "true") "Bool !=< Nat");
  it "should infer local record parameters before opening field arguments"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let program body =
        {|
record R (A B : Set) : Set where
  no-eta-equality
  field run : A → B
open R
get : R (Bool → Bool) (Bool → Bool)
get = local
  where
  local : R _ _
  run local f x = |}
        ^ body ^ "\n"
      in
      accepts ~options (program "f x");
      rejects ~options (program "f") "Bool → Bool !=< Bool";
      rejects ~options (program "missing") "not in scope: missing");
  let mixed_record endpoint f g law =
    {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
record R : Set where
  constructor mk
  field
    f : Nat → Nat
    g : Nat → Nat
    law : (n : Nat) → |}
    ^ endpoint
    ^ {|
open R
test : Nat → R
test zero = mk (λ n → n) (λ n → n) (λ n i → n)
f (test (suc m)) n = |}
    ^ f ^ "\ng (test (suc m)) n = " ^ g ^ "\nlaw (test (suc m)) n i = " ^ law
    ^ "\n"
  in
  it "should recheck mixed copattern laws through sibling projections"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source f = mixed_record "f (g n) ≡ n" f "n" in
      let proof = "f (test (suc m)) (g (test (suc m)) n)" in
      accepts ~bare:true ~options (source "n" proof);
      accepts ~bare:true ~options
        (source "n" "test (suc m) .f (test (suc m) .g n)");
      rejects ~bare:true ~options (source "suc n" proof) "unsolved constraint";
      rejects ~bare:true ~options
        (source "f (test (suc m)) n" proof)
        "termination checking failed for test";
      rejects ~bare:true ~options
        (source "n" "f (test (suc m)) (suc n)")
        "unsolved constraint";
      rejects ~bare:true ~options
        (source "n" "f (test (suc m)) (law (test (suc m)) n i)")
        "termination checking failed for test");
  it "should check a sibling after trailing arguments in a mixed path branch"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source f law =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
record R : Set where
  constructor mk
  field
    f : Nat
    law : f ≡ f
open R
test : (m n : Nat) → mk n (λ _ → n) ≡ mk n (λ _ → n)
test zero n j = mk n (λ _ → n)
test (suc m) n j .f = |}
        ^ f ^ "\ntest (suc m) n j .law i = " ^ law ^ "\n"
      in
      let first = "test (suc m) n j .f" in
      accepts ~bare:true ~options (source "n" first);
      accepts ~bare:true ~options (source "n" "f (test (suc m) n j)");
      rejects ~bare:true ~options
        (source "n" ("suc (" ^ first ^ ")"))
        "at the endpoint i0";
      rejects ~bare:true ~options (source first first)
        "termination checking failed for test";
      rejects ~bare:true ~options
        (source "n" "test (suc m) n j .law i")
        "termination checking failed for test");
  it "should retain the recursive edge when a sibling computes by induction"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source argument =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
record R : Set where
  constructor mk
  field
    f : Nat
    law : f ≡ f
open R
test : Nat → Nat → R
test zero n = mk n (λ _ → n)
test (suc m) n .f = suc (test |}
        ^ argument ^ {| n .f)
test (suc m) n .law i = test (suc m) n .f
|}
      in
      accepts ~bare:true ~options (source "m");
      rejects ~bare:true ~options (source "(suc m)")
        "termination checking failed for test");
  it "should distinguish a sibling projection from a mixed field cycle"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source f g = mixed_record "n ≡ n" f g "n" in
      let first = "f (test (suc m)) n" and second = "g (test (suc m)) n" in
      accepts ~bare:true ~options (source second "n");
      accepts ~bare:true ~options (source "n" first);
      rejects ~bare:true ~options
        (source "g (test (suc (f (test (suc m)) n))) n" "m")
        "termination checking failed for test";
      rejects ~bare:true ~options
        (source "test (suc (test (suc m) .f n)) .g n" "m")
        "termination checking failed for test";
      rejects ~bare:true ~options (source first "n")
        "termination checking failed for test";
      rejects ~bare:true ~options (source second first)
        "termination checking failed for test");
  it "should check nested fields in a constructor branch" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source field result =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record R : Set where
  constructor r
  field left right : Nat
record S : Set where
  constructor s
  field top : R
        next : Nat
open R
open S
pair : Nat → S
pair zero = s (r zero zero) zero
left (top (pair (suc n))) = n
|}
        ^ field ^ {|
next (pair (suc n)) = n
proof : pair 2 ≡ s (r |} ^ result
        ^ ") 1\nproof = refl\n"
      in
      let right = "right (top (pair (suc n))) = suc n" in
      accepts ~bare:true ~options (source right "1 2");
      rejects ~bare:true ~options (source right "2 1") "!=<";
      rejects ~bare:true ~options (source "" "1 2")
        "no clause defines the field right";
      rejects ~bare:true ~options
        (source "next (top (pair (suc n))) = suc n" "1 2")
        "next is not a field of the record type R");
  let interleaved =
    {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record R : Set where
  constructor mk
  field f g : Nat
test : Nat → Nat → R
test zero m = mk m zero
R.f (test (suc n) zero) = n
|}
  in
  it "should collect interleaved fields across disjoint constructor branches"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let partial =
        interleaved
        ^ {|
R.f (test (suc n) (suc m)) = m
R.g (test (suc n) zero) = suc n
|}
      in
      let complete = partial ^ "R.g (test (suc n) (suc m)) = n\n" in
      let laws =
        {|
left : test 3 0 ≡ mk 2 3
left = refl
right : test 3 2 ≡ mk 1 2
right = refl
|}
      in
      accepts ~bare:true ~options (complete ^ laws);
      rejects ~bare:true ~options partial "no clause defines the field g";
      (* Agda warns about the duplicate, checks its body and keeps the first. *)
      let duplicate body =
        complete ^ "R.g (test (suc n) zero) = " ^ body ^ "\n"
      in
      accepts ~bare:true ~options (duplicate "n" ^ laws);
      rejects ~bare:true ~options (duplicate "Set") "Set₁ !=< Nat");
  it "should keep overlapping clauses and distinct pattern binders apart"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let blocked clauses =
        rejects ~bare:true ~options (interleaved ^ clauses)
          "incomplete pattern matching"
      in
      blocked {|
test (suc n) m = mk n m
R.g (test (suc n) zero) = suc n
|};
      (* The earlier catchall gives g the value zero at (3, 0). *)
      blocked
        {|
R.g (test (suc n) m) = m
R.g (test (suc n) zero) = suc n
R.f (test (suc n) (suc m)) = m
R.g (test (suc n) (suc m)) = n
wrong : test 3 0 ≡ mk 2 3
wrong = refl
|};
      (* The binder n of the first clause is not in scope under k. *)
      blocked
        {|
R.f (test (suc n) (suc m)) = m
R.g (test (suc k) zero) = suc n
R.g (test (suc n) (suc m)) = n
|});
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
        "Nat !=< A");
  it "should project fields written as operands of a clause-head operator"
    (fun () ->
      let source result clause =
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
record Inner : Set where
  field value : Nat
record Outer : Set where
  field poset : Inner
open Outer using (poset)
_! : |}
        ^ result ^ "\n" ^ clause ^ "\n"
      in
      accepts ~bare:true
        (source "Outer"
           {|(.poset !) .Inner.value = zero
proof : Inner.value (poset _!) ≡ zero
proof = refl|});
      rejects ~bare:true
        (source "Outer" "(.Inner.value !) .Inner.value = zero")
        "value is not a field of the record type Outer";
      rejects ~bare:true
        (source "Nat → Outer" "(.poset !) .Inner.value = zero")
        "after its 1 explicit arguments";
      accepts ~bare:true
        (source "(n : Nat) → n ≡ zero → Nat" "(.zero !) refl = zero");
      accepts ~bare:true
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
record R : Set where
  field value : Nat → Nat
open R using (value)
!_ : R
! .value = λ x → x
_$_ : Nat → R
x $ .value = λ _ → x
_#_ : R
.value # x = x
prefix : value !_ 5 ≡ 5
prefix = refl
infix-left : value (_$_ 3) 5 ≡ 3
infix-left = refl
infix-right : value _#_ 5 ≡ 5
infix-right = refl
|});
  it "should check a mixed prefix dot pattern after the field argument"
    (fun () ->
      let options =
        "{-# OPTIONS --safe --without-K --no-postfix-projections #-}\n"
      in
      (* Reduced from agda-unimath's truncated-types. Only the run clause
         can use refl to refine y. Its sibling still sees independent inputs. *)
      let branch run =
        {|
record R (x y : ℕ) : Set where
  constructor pack
  field
    key : ℕ
    run : x ≡ y → ℕ
open R

T : Bool → ℕ → ℕ → Set
T true x y = R x y
T false x y = ℕ

f : (b : Bool) (x y : ℕ) → T b x y
key (f true x y) = y
|}
        ^ run ^ "f false x y = x\n"
      in
      accepts ~options
        (branch "run (f true x .x) refl = suc x\n"
        ^ {|
first : key (f true 3 4) ≡ 4
first = refl

extra : run (f true 2 2) refl ≡ 3
extra = refl

ordinary : f false 5 6 ≡ 5
ordinary = refl
|}
        );
      rejects ~options
        (branch "run (f true x .0) refl = suc x\n")
        "this dot pattern";
      rejects ~options
        (branch "run (f true x .x) p = suc x\n")
        "this dot pattern";
      rejects ~options (branch "run (f true x .x) refl = y\n") "not in scope: y";
      rejects ~options (branch "run (f true x .x) refl = false\n") "!=<";
      rejects ~options (branch "") "no clause defines the field run");
  it "should keep mixed projection binders distinct and reject overlapping rows"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let record =
        {|
record R : Set where
  constructor pack
  field
    key : ℕ
    run : ℕ → ℕ
open R
|}
      in
      rejects ~options
        (record
       ^ {|
f : ℕ → Bool → ℕ → R
key (f x true y) = x
run (f x true y) x = x
f x false y = pack y suc
|}
        )
        "a shadowed variable";
      rejects ~options
        (record
       ^ {|
f : ℕ → ℕ → R
key (f (suc x) y) = x
run (f (suc x) y) (suc x) = x
run (f (suc x) y) zero = 0
f zero y = pack y suc
|}
        )
        "a shadowed variable";
      rejects ~options
        (record
       ^ {|
data Flag : ℕ → Set where
  yes no : Flag zero
x : ℕ
x = 0

f : (n : ℕ) → Flag n → ℕ → R
key (f .x yes x) = x
run (f .x yes y) n = n
f .x no y = pack y suc
|}
        )
        "a shadowed variable";
      rejects ~options
        (record
       ^ {|
f : Bool → ℕ → R
key (f true x) = x
run (f true y) n = n
f b y = pack y suc
|}
        )
        "no clause defines the field run");
  it "should check each mixed projection's where block in its own scope"
    (fun () ->
      let source ?(first = "m = n") ?(second = "n") ?(recursive = "f n")
          ?(result = "3") () =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

record Pair (A B : Set) : Set where
  constructor pair
  field left : A
        right : B
open Pair using (left; right)

f : Nat → Pair Nat (Pair Nat Nat)
left (f (suc n)) = m
  where
  %s
left (right (f (suc n))) = %s
right (right (f (suc n))) = suc (right (right m))
  where
  m = %s
f zero with zero
... | _ = pair 0 (pair 0 0)

ok : f 3 ≡ pair 2 (pair 2 %s)
ok = refl
|}
          first second recursive result
      in
      accepts ~bare:true (source ());
      rejects ~bare:true (source ~result:"4" ()) "!=<";
      rejects ~bare:true (source ~second:"m" ()) "not in scope: m";
      rejects ~bare:true
        (source ~first:"m = n\n  n = 1" ())
        "duplicate definition of n";
      rejects ~bare:true
        (source ~first:"m = n\n  z : Nat\n  z = Pair" ())
        "!=< Nat";
      rejects ~bare:true (source ~recursive:"n" ()) "Nat !=< Pair";
      rejects ~bare:true
        (source ~recursive:"f (suc n)" ())
        "termination checking failed");
  it "should preserve qualified fields when grouping mixed clauses" (fun () ->
      let source rhs =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Pair : Set where
  constructor pair
  field a b : Nat
fill : {n : Nat} → Pair
Pair.a (fill {n = zero}) = 0
Pair.b (fill {n = zero}) = |}
        ^ rhs
        ^ {|
fill {n = suc n} = pair n n
ok : fill {zero} ≡ pair 0 1
ok = refl
|}
      in
      accepts ~bare:true ~options (source "1");
      rejects ~bare:true ~options (source "2") "!=<");
  it "should refine an outer natural before comparing a function field"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source rhs =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data Empty : Set where
D : Nat → Set
D zero = Empty
D (suc n) = Nat
record R (n : Nat) : Set where
  field run : D n → Nat
open R
test : (n : Nat) (r : R n) → r ≡ r
run (test (suc n) r i) x = |}
        ^ rhs ^ "\n"
      in
      accepts ~bare:true ~options (source "run r x");
      rejects ~bare:true ~options (source "zero") "at the endpoint i0");
  it "should compare a path field at a fresh interval in each natural branch"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source zero successor =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
D : Nat → Set
D zero = Bool
D (suc n) = Nat

record R (n : Nat) : Set where
  field
    fst : D n
    snd : fst ≡ fst
open R
flat : ∀ {n} → R n → R n
fst (flat r) = fst r
snd (flat r) j = fst r
freeze : ∀ n → R n → R n
freeze zero r = r
freeze (suc n) r = r
test : (n : Nat) (r : R n) (p : flat r ≡ freeze n r) → flat r ≡ freeze n r
fst (test n r p i) = fst (p i)
snd (test zero r p i) j = |}
        ^ zero ^ "\nsnd (test (suc n) r p i) = " ^ successor ^ "\n"
      in
      let point = "snd (p i) j" and path = "snd (p i)" in
      accepts ~bare:true ~options (source point path);
      (* A constant path agrees at all corners but loses the loop at i1. *)
      rejects ~bare:true ~options (source "fst (p i)" path) "at the endpoint i1";
      rejects ~bare:true ~options
        (source point "λ j → fst (p i)")
        "at the endpoint i1");

  it "should check both branches of a natural split after projection" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let line zero successor =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
record R : Set where
  field run : Nat → Nat
open R
refresh : R → R
run (refresh r) = λ { zero → run r zero ; (suc n) → run r (suc n) }
test : (r : R) → refresh r ≡ r
run (test r i) zero = |}
        ^ zero ^ "\nrun (test r i) (suc n) = " ^ successor ^ "\n"
      in
      accepts ~bare:true ~options (line "run r zero" "run r (suc n)");
      rejects ~bare:true ~options
        (line "zero" "run r (suc n)")
        "at the endpoint i0";
      rejects ~bare:true ~options
        (line "run r zero" "run r n")
        "at the endpoint i0");
  it "should check both endpoints of a path defined by projections" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let path last =
        pair
        ^ {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
postulate rise : zero ≡p 1
line : (p : zero ≡p zero) → (zero , zero) ≡p (zero , zero)
line p i .fst = p i
line p i .snd = |}
        ^ last ^ "\n"
      in
      accepts ~options (path "zero");
      rejects ~options (path "suc zero") "at the endpoint i0";
      rejects ~options (path "rise i") "at the endpoint i1";
      rejects ~options (path "primIMax i i0") "!=<");
  it "should check projections after applying a path between functions"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let program body =
        pair
        ^ {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
postulate rise : zero ≡p 1
f g : ℕ → ℕ × ℕ
f x = x , zero
g x = x , 1
line : f ≡p g
line i x .fst = x
line i x .snd = |}
        ^ body ^ "\n"
      in
      accepts ~options (program "rise i");
      rejects ~options (program "zero") "at the endpoint i1";
      rejects ~options (program "1") "at the endpoint i0";
      rejects ~options (program "x") "at the endpoint i0");
  it "should settle implicit carriers after the dependent path fields"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let line carrier element =
        {|
record Point : Set₁ where
  constructor point
  field
    Carrier : Set
    elem : Carrier
open Point
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
choose : {X : Set} → Set
choose {X} = |}
        ^ carrier
        ^ {|
p : point Bool true ≡p point Bool true
p i .Carrier = choose
p i .elem = |}
        ^ element ^ "\n"
      in
      accepts ~options (line "X" "true");
      rejects ~options (line "X" "false") "at the endpoint i0";
      rejects ~options (line "Bool" "true") "unsolved metavariable");
  it "should compare glued field arguments on their whole extent" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let line value =
        {|
open import Agda.Primitive.Cubical renaming (primINeg to ~_ ; primIMax to _∨_)
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Sigma
eq : Bool ≃ Bool
fst eq n = n
fst (equiv-proof (snd eq) n) = n , (λ _ → n)
snd (equiv-proof (snd eq) n) (m , p) i = p (~ i) , (λ j → p (~ i ∨ j))
G : I → Set
G i = primGlue Bool {φ = ~ i ∨ i} (λ _ → Bool) (λ _ → eq)
record Box (i : I) : Set where
  constructor box
  field value : G i
open Box
pack : (i : I) → G i
pack i = prim^glue {φ = ~ i ∨ i} {T = λ o → fst (pair o)} {e = λ o → snd (pair o)}
         (λ { (i = i0) → true ; (i = i1) → true }) true
  where
  pair : Partial (~ i ∨ i) (Σ Set (λ T → T ≃ Bool))
  pair (i = i0) = Bool , eq
  pair (i = i1) = Bool , eq
line : (i : I) → box {i} (pack i) ≡p box {i} (pack i)
line i j .value = prim^glue {φ = ~ i ∨ i} {T = λ _ → Bool} {e = λ _ → eq} (λ _ → |}
        ^ value ^ ") " ^ value ^ "\n"
      in
      accepts ~options (line "true");
      rejects ~options (line "false") "at the endpoint i0");
  it "should compare Glue systems under the map field of a square" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let square image =
        {|
open import Agda.Primitive.Cubical renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_; itIsOne to 1=1)
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
open import Agda.Builtin.Sigma
record R : Set₁ where
  field
    carrier : Set
    map : carrier → carrier
open R
module _ (U : R) (p : (v : carrier U) → map U v ≡p map U v) where
  A = carrier U
  f = map U
  eq : A ≃ A
  fst eq n = n
  fst (equiv-proof (snd eq) n) = n , (λ _ → n)
  snd (equiv-proof (snd eq) n) (m , p) i = p (~ i) , (λ j → p (~ i ∨ j))
  pair : (j : I) → Partial (~ j ∨ j) (Σ Set (λ T → T ≃ A))
  pair j = λ { (j = i0) → A , eq ; (j = i1) → A , eq }
  line : U ≡p U
  carrier (line j) = primGlue A {φ = ~ j ∨ j} (λ o → fst (pair j o)) (λ o → snd (pair j o))
  map (line j) x =
    primHComp (λ k → λ { (j = i0) → f x ; (j = i1) → f x })
      (prim^glue {φ = ~ j ∨ j} (λ { (j = i0) → f x ; (j = i1) → f x })
        |}
        ^ image
        ^ {|)
  square : line ≡p (λ _ → U)
  carrier (square i j) = primGlue A {φ = i ∨ ~ j ∨ j} (λ _ → A) (λ _ → eq)
  map (square i j) x =
    primHComp (λ k → λ { (i = i1) → f x ; (j = i0) → f x ; (j = i1) → f x })
      (prim^glue {φ = j ∨ ~ j ∨ i} (λ { (j = i0) → f x ; (j = i1) → f x ; (i = i1) → f x })
        (f (prim^unglue {φ = j ∨ ~ j ∨ i} x)))
|}
      in
      accepts ~options (square "(f (prim^unglue {φ = ~ j ∨ j} x))");
      rejects ~options
        (square "(p (prim^unglue {φ = ~ j ∨ j} x) j)")
        "at the endpoint i0");
  it "should check all four edges of a projected square" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let square body =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
record R : Set where
  constructor box
  field value : ℕ
open R
base : box zero ≡p box zero
base i = box zero
square : (p : zero ≡p zero) → base ≡p base
square p i j .value = |}
        ^ body ^ "\n"
      in
      accepts ~options (square "zero");
      rejects ~options (square "p i") "at the endpoint i0";
      rejects ~options (square "p j") "at the endpoint i0";
      rejects ~options (square "p (primIMin i j)") "at the endpoint i1");
  it "should compare a projected function on every line of its split" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let example payload =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
data S (A : Set) : Set where
  n s : S A
  line : A → n ≡ s
record F : Set where
  field run : S Bool → S Bool
open F
fix : Bool → F
fix b .run n = n
fix b .run s = s
fix b .run (line a j) = line b j
map : (x y : Bool) → x ≡ y → fix x ≡ fix y
map x y p i .run n = n
map x y p i .run s = s
map x y p i .run (line a j) = line |}
        ^ payload ^ " j\n"
      in
      accepts ~bare:true ~options (example "(p i)");
      rejects ~bare:true ~options (example "y") "at the endpoint i0";
      rejects ~bare:true ~options (example "x") "at the endpoint i1";
      rejects ~bare:true ~options (example "a") "at the endpoint i0");
  it "should check projected endpoints without enabling record eta" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let line =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
record R : Set where
  no-eta-equality
  constructor box
  field value : ℕ
open R
line : (r : R) → box (value r) ≡p r
|}
      in
      accepts ~options (line ^ "value (line r i) = value r\n");
      rejects ~options
        (line ^ "value (line r i) = suc (value r)\n")
        "at the endpoint i0";
      rejects ~options (line ^ "line r i = r\n") "at the endpoint i0");
  it "should select a sibling after a path projection and an argument"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let program first second =
        pair
        ^ {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
point : (ℕ → ℕ × ℕ) × ℕ
point = (λ n → n , n) , zero
line : point ≡p point
line i .fst n .fst = |}
        ^ first ^ "\nline i .fst n .snd = " ^ second ^ "\nline i .snd = zero\n"
      in
      let sibling = "line i .fst n .fst" in
      accepts ~options
        (program "n" sibling
       ^ "ok : (i : I) → line i .fst 2 .snd ≡p 2\nok i j = 2\n");
      rejects ~options (program "suc n" sibling) "at the endpoint i0";
      rejects ~options
        (program "n" "line i .fst n .snd")
        "termination checking failed");
  it "should follow only written nested projections at a path boundary"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let program =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
record Inner : Set where
  no-eta-equality
  constructor box
  field value : Bool
record Outer : Set where
  constructor outer
  field child : Inner
open Inner
open Outer
line : (r : Inner) → outer (box (value r)) ≡p outer r
|}
      in
      accepts ~options (program ^ "line r i .child .value = value r\n");
      rejects ~options
        (program ^ "line r i .child .value = true\n")
        "at the endpoint i0";
      rejects ~options (program ^ "line r i .child = r\n") "at the endpoint i0");
  it "should ensure that a function is defined by the fields of its result"
    (fun () ->
      (* Written before the function or after it, the projection is the same. *)
      accepts
        (pair
       ^ {|
before : ℕ → ℕ × Bool
fst (before n) = suc n
snd (before n) = true
after : ℕ → ℕ × Bool
after n .fst = suc n
after n .snd = true
a : fst (before 2) ≡ 3
a = refl
b : after 2 .snd ≡ true
b = refl
c : ∀ n → before n ≡ (suc n , true)
c n = refl
d : ∀ n → before n ≡ after n
d n = refl
constant : ℕ × Bool
fst constant = 0
snd constant = false
e : constant ≡ (0 , false)
e = refl
|}
        ));
  it "should ensure that a missing field is covered by an empty argument"
    (fun () ->
      (* Every value of [Lift ⊥] holds a [⊥], so [f] and [g] need no
         clause; with a type that has values they do. *)
      let record_ =
        {|
record Lift (A : Set) : Set where
  field lower : A
record R : Set₁ where
  field
    A : Set
    f : A → ℕ
    g : ∀ {a : A} → f a ≡ f a
open R
|}
      in
      accepts (record_ ^ "r : R\nr .A = Lift ⊥\n");
      rejects ~options:"{-# OPTIONS --no-infer-absurd-clauses #-}\n"
        (record_ ^ "r : R\nr .A = Lift ⊥\n")
        "no clause defines the field f of r";
      (* The empty part can be a later field, and a later argument. *)
      accepts
        {|
record Pair (A B : Set) : Set where
  field
    fst : A
    snd : B
record S : Set₁ where
  field
    A : Set
    h : (ℕ → ℕ) → A → ℕ
open S
s : S
s .A = Pair ℕ ⊥
|};
      rejects
        (record_ ^ "r : R\nr .A = ℕ\n")
        "incomplete pattern matching: no clause defines the field f of r");
  it "should ensure that a qualified projection copy names its projection"
    (fun () ->
      (* [R.x] after [open M ℕ] is a copy that still projects. *)
      accepts
        {|
module M (A : Set) where
  record R : Set where
    field x : A
open M ℕ
r : R
r .R.x = 3
t : R.x r ≡ 3
t = refl
|});
  it "should ensure that fields match, recurse, and use with" (fun () ->
      accepts
        (pair
       ^ {|
count : ℕ → ℕ × Bool
fst (count zero) = 0
fst (count (suc n)) = fst (count n)
snd (count zero) = true
snd (count (suc n)) = false
a : count 3 ≡ (0 , false)
a = refl
choose : ℕ → ℕ × Bool
fst (choose n) with n
... | zero = 1
... | suc m = m
snd (choose n) = true
b : fst (choose 0) ≡ 1
b = refl
c : fst (choose 5) ≡ 4
c = refl
|}
        );
      (* The clauses of the fields may alternate. *)
      accepts
        (pair
       ^ {|
flip : Bool → ℕ × Bool
fst (flip true) = 1
snd (flip true) = false
fst (flip false) = 0
snd (flip false) = true
a : flip false ≡ (0 , true)
a = refl
|}
        ));
  it "should ensure that projections nest and take further arguments" (fun () ->
      accepts
        (pair
       ^ {|
nest : ℕ → (ℕ × Bool) × ℕ
fst (fst (nest n)) = n
snd (fst (nest n)) = false
snd (nest n) = n + n
a : nest 2 ≡ ((2 , false) , 4)
a = refl
later : ℕ → (ℕ × Bool) × ℕ
later n .fst .fst = n
later n .fst .snd = false
later n .snd = n + n
b : ∀ n → nest n ≡ later n
b n = refl
function : ℕ → (ℕ → ℕ) × Bool
fst (function n) m = n + m
snd (function n) = true
c : fst (function 2) 3 ≡ 5
c = refl
|}
        ));
  it "should keep hidden patterns on the field side of a projection" (fun () ->
      accepts
        {|record Smash (A : Set) : Set where
  field smash : {x y : A} → x ≡ y
open Smash {{...}}
instance
  law : {A : Set} {a b : A} → Smash (a ≡ b)
  smash {{law}} {x = refl} {refl} = refl
|};
      let prefix =
        {|record R : Set where
  field pick : {x : ℕ} → ℕ
open R
r : {x : ℕ} → R
|}
      in
      let result n =
        prefix ^ "pick r {x = n} = n\nproof : pick (r {1}) {2} ≡ " ^ n
        ^ "\nproof = refl\n"
      in
      accepts (result "2");
      rejects (result "1") "!=<";
      rejects (prefix ^ "pick r {n} {m} = n\n") "too many arguments";
      rejects
        {|record R : Set where
  field pick : {y : ℕ} → ℕ
open R
r : {x : ℕ} → R
pick r {x = n} = n
|}
        "unexpected hidden argument pattern");
  it "should align labelled arguments before the hidden field patterns"
    (fun () ->
      let prefix =
        {|record R : Set where
  field pick : {n : ℕ} → ℕ
open R
r : {a x : ℕ} → {{b : Bool}} → {n : ℕ} → R
|}
      in
      let clause patterns = prefix ^ "pick (r " ^ patterns ^ ") {n} = n\n" in
      let result patterns expected =
        clause patterns ^ "proof : pick (r {1} {2} {{true}} {3}) {4} ≡ "
        ^ expected ^ "\nproof = refl\n"
      in
      accepts (result "{x = x}" "4");
      accepts (result "{{b = b}}" "4");
      rejects (result "{x = x}" "3") "!=<";
      List.iter
        (fun patterns ->
          rejects (clause patterns)
            "unexpected hidden argument pattern before projection")
        [ "{x = x} {b = b}"; "{n = x} {n = y}"; "{{b = b}} {x = x}" ]);
  it "should ensure that hidden arguments stay in place" (fun () ->
      accepts
        (pair
       ^ {|
r : {A : Set} → ℕ → {B : Set} → ℕ × Bool
fst (r n) = n
snd (r {A} n {B}) = true
a : fst (r {ℕ} 4 {Bool}) ≡ 4
a = refl
|}
        );
      rejects
        (pair ^ "r : ℕ → ℕ → ℕ × Bool\nfst (r n) = n\nsnd (r n m) = true\n")
        "the projection fst applies to r after its 2 explicit arguments, but 1 \
         are matched here");
  it "should ensure that a later field sees the fields given before it"
    (fun () ->
      accepts
        (sigma ^ "dep : Bool → Σ Bool T\nπ₁ (dep b) = true\nπ₂ (dep b) = 5\n");
      (* A field is known to the clauses that follow all of its own. *)
      rejects
        (sigma ^ "dep : Bool → Σ Bool T\nπ₂ (dep b) = 5\nπ₁ (dep b) = true\n")
        "unsolved constraint";
      rejects
        (sigma
       ^ {|
dep : Bool → Σ Bool T
π₁ (dep true) = true
π₂ (dep false) = 5
π₁ (dep false) = true
π₂ (dep true) = 5
|}
        )
        "unsolved constraint");
  it "should ensure that every field must be defined and belong to the result"
    (fun () ->
      rejects
        (pair ^ "p : ℕ → ℕ × Bool\nfst (p n) = suc n\n")
        "incomplete pattern matching: no clause defines the field snd of p";
      rejects
        (pair ^ "p : ℕ → ℕ\nfst (p n) = suc n\n")
        "p cannot be defined by projections: its result type Nat is not a \
         record type";
      rejects
        (pair ^ sigma ^ "p : ℕ → ℕ × Bool\nπ₁ (p n) = true\nsnd (p n) = true\n")
        "π₁ is not a field of the record type Nat × Bool";
      rejects (pair ^ "fst (p n) = 1\n") "missing type signature for p");
  it "should compute a nested sibling without re-entering its caller" (fun () ->
      let fields =
        pair
        ^ {|
value : ℕ → ℕ × (ℕ × ℕ)
value n .fst = n
value n .snd .fst = suc n
value n .snd .snd = |}
      in
      let sibling = fields ^ "value n .snd .fst\n" in
      accepts (sibling ^ "ok : value 2 ≡ (2 , (3 , 3))\nok = refl\n");
      rejects (sibling ^ "bad : value 2 ≡ (2 , (3 , 2))\nbad = refl\n") "!=<";
      rejects (fields ^ "value n .snd .snd\n") "termination checking failed");
  it "should restore relevance before checking a sibling projection" (fun () ->
      let fields visible copy =
        {|
record View : Set where
  field
    .hidden : ℕ
    visible : ℕ
    copy : ℕ
open View
build : .ℕ → ℕ → View
build secret n .hidden = secret
build secret n .visible = |}
        ^ visible ^ "\nbuild secret n .copy = " ^ copy ^ "\n"
      in
      let project = "build secret n .visible" in
      let sibling = fields "suc n" project in
      accepts (sibling ^ "ok : build 10 2 .copy ≡ 3\nok = refl\n");
      rejects (sibling ^ "bad : build 10 2 .copy ≡ 10\nbad = refl\n") "!=<";
      rejects (fields "secret" project) "secret is irrelevant";
      rejects (fields "suc n" "secret") "secret is irrelevant");
  it "should distinguish calls to different fields of a path" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let path first second =
        pair
        ^ {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
p : (zero , zero) ≡p (zero , zero)
p i .fst = |}
        ^ first ^ "\np i .snd = " ^ second ^ "\n"
      in
      accepts ~options
        (path "zero" "p i .fst"
       ^ {|
test : (i : I) → p i .snd ≡p zero
test i j = zero
r : (zero , zero) ≡p (zero , zero)
r i .fst = zero
r i .snd = zero
eq : (i : I) → p i ≡p r i
eq i j = p i
|}
        );
      rejects ~options (path "zero" "p i .snd") "termination checking failed";
      rejects ~options
        (path "p i .snd" "p i .fst")
        "termination checking failed");
  it "should ensure that recursion through a field must decrease" (fun () ->
      rejects
        (pair ^ "p : ℕ → ℕ × Bool\nfst (p n) = fst (p n)\nsnd (p n) = true\n")
        "termination checking failed";
      rejects
        (pair ^ "p : ℕ → ℕ × Bool\nfst (p n) = 0\nsnd (p n) = snd (p (suc n))\n")
        "termination checking failed");
  it
    "should ensure that an irrelevant field may take irrelevant arguments apart"
    (fun () ->
      accepts
        (irrelevant
       ^ {|
keep : {A : Set} → .(Irr A) → Irr A
irr (keep [ a ]) = a
pick : .Bool → Irr ℕ
irr (pick true) = 1
irr (pick false) = 0
local : .ℕ → Irr ℕ
irr (local n) = helper n
  where
  helper : ℕ → ℕ
  helper m = m
|}
        );
      (* Outside an irrelevant field the argument stays out of reach. *)
      rejects
        (irrelevant ^ "bad : {A : Set} → .(Irr A) → Irr A\nbad [ a ] = [ a ]\n")
        "cannot match on an irrelevant argument");
  it "should check projections after refining the branch type" (fun () ->
      accepts
        (pair
       ^ {|
mixed : ℕ → ℕ × Bool
mixed zero = 0 , true
fst (mixed (suc n)) = n
snd (mixed (suc n)) = false
ok : mixed 3 ≡ (2 , false)
ok = refl
|}
        );
      let branch field =
        pair
        ^ {|
T : Bool → Set
T true = ℕ × (ℕ → ℕ)
T false = ℕ
branch : (b : Bool) → T b
branch true .fst = 2
|}
        ^ field ^ "branch false = 4\n"
      in
      accepts
        (branch "branch true .snd x = suc x\n"
        ^ "test : snd (branch true) 3 ≡ 4\ntest = refl\n");
      rejects (branch "") "no clause defines the field snd";
      rejects (branch "branch true .snd x = false\n") "!=<");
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
let () =
  describe "with and copattern differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* A clause is dropped one time in six, which leaves a case missing. *)
  let keep state = pick state 6 <> 0 in
  let number state vars =
    match pick state 4 with
    | 0 -> "zero"
    | 1 -> "(suc zero)"
    | _ -> (
        match vars with
        | [] -> "zero"
        | _ -> List.nth vars (pick state (List.length vars)))
  in
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    let clause state line = if keep state then add line in
    for d = 0 to pick state 2 do
      match pick state 9 with
      | 0 ->
          (* with on a Boolean, then on a number in one branch. *)
          add (Printf.sprintf "w%d : ℕ → Bool → ℕ\n" d);
          add (Printf.sprintf "w%d n b with b\n" d);
          clause state
            (Printf.sprintf "... | true = %s\n" (number state [ "n" ]));
          if pick state 2 = 0 then (
            add "... | false with n\n";
            clause state
              (Printf.sprintf "...   | zero = %s\n" (number state [ "n" ]));
            clause state
              (Printf.sprintf "...   | suc m = %s\n"
                 (number state [ "m"; "n" ])))
          else
            clause state
              (Printf.sprintf "... | false = %s\n" (number state [ "n" ]))
      | 1 ->
          (* with on two values at once. *)
          add (Printf.sprintf "w%d : Bool → ℕ → ℕ\n" d);
          add (Printf.sprintf "w%d b n with b | isZero n\n" d);
          let pairs =
            [|
              ("true", "true");
              ("true", "false");
              ("false", "true");
              ("false", "false");
            |]
          in
          for i = 0 to 3 do
            let p, q = pairs.(i) in
            clause state
              (Printf.sprintf "... | %s | %s = %s\n" p q (number state [ "n" ]))
          done
      | 2 ->
          (* with ... in, using the equation in one branch. *)
          add (Printf.sprintf "w%d : (n : ℕ) → ℕ\n" d);
          add (Printf.sprintf "w%d n with isZero n in eq\n" d);
          clause state
            (if pick state 2 = 0 then "... | true = zero\n"
             else "... | true = zero-pos n eq\n");
          clause state "... | false = n\n"
      | 3 ->
          (* with abstracts the scrutinee in the goal. *)
          add (Printf.sprintf "w%d : (b : Bool) → not (not b) ≡ b\n" d);
          add
            (Printf.sprintf "w%d b with %s\n" d
               (if pick state 4 = 0 then "not b" else "b"));
          clause state "... | true = refl\n";
          clause state "... | false = refl\n"
      | 4 ->
          (* rewrite by a lemma proved by induction. *)
          add
            (Printf.sprintf
               "w%d : (n : ℕ) → Vec ℕ (n + zero) → Vec ℕ n\n\
                w%d n v rewrite %s = v\n"
               d d
               (if pick state 4 = 0 then "+zero (suc n)" else "+zero n"))
      | 5 ->
          (* with below a constructor pattern of an indexed family. *)
          add (Printf.sprintf "w%d : {n : ℕ} → Vec ℕ n → ℕ\n" d);
          clause state (Printf.sprintf "w%d nil = zero\n" d);
          add (Printf.sprintf "w%d (cons x xs) with isZero x\n" d);
          clause state
            (Printf.sprintf "... | true = %s\n" (number state [ "x" ]));
          clause state (Printf.sprintf "... | false = w%d xs\n" d)
      | 6 ->
          (* A stream by copatterns, sometimes deep ones. *)
          add (Printf.sprintf "s%d : ℕ → Stream\n" d);
          if pick state 2 = 0 then (
            clause state
              (Printf.sprintf "hd (s%d n) = %s\n" d (number state [ "n" ]));
            clause state (Printf.sprintf "tl (s%d n) = s%d (suc n)\n" d d))
          else (
            clause state
              (Printf.sprintf "hd (s%d n) = %s\n" d (number state [ "n" ]));
            clause state
              (Printf.sprintf "hd (tl (s%d n)) = %s\n" d (number state [ "n" ]));
            clause state (Printf.sprintf "tl (tl (s%d n)) = s%d n\n" d d))
      | 7 ->
          (* Copatterns with a split under one projection, or with. *)
          add (Printf.sprintf "p%d : ℕ → Pair\n" d);
          if pick state 2 = 0 then (
            clause state (Printf.sprintf "fst (p%d zero) = zero\n" d);
            clause state (Printf.sprintf "fst (p%d (suc n)) = n\n" d))
          else (
            add (Printf.sprintf "fst (p%d n) with isZero n\n" d);
            clause state "... | true = zero\n";
            clause state
              (Printf.sprintf "... | false = %s\n" (number state [ "n" ])));
          clause state
            (Printf.sprintf "snd (p%d n) = %s\n" d (number state [ "n" ]))
      | _ ->
          (* A copattern lambda. *)
          add (Printf.sprintf "c%d : ℕ → Pair\nc%d n = λ where\n" d d);
          clause state (Printf.sprintf "  .fst → %s\n" (number state [ "n" ]));
          clause state (Printf.sprintf "  .snd → %s\n" (number state [ "n" ]))
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude
    ^ "data Vec (A : Set) : ℕ → Set where\n\
      \  nil : Vec A zero\n\
      \  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\
       record Stream : Set where\n\
      \  coinductive\n\
      \  field\n\
      \    hd : ℕ\n\
      \    tl : Stream\n\
       open Stream\n\
       record Pair : Set where\n\
      \  field\n\
      \    fst snd : ℕ\n\
       open Pair\n\
       not : Bool → Bool\n\
       not true = false\n\
       not false = true\n\
       isZero : ℕ → Bool\n\
       isZero zero = true\n\
       isZero (suc _) = false\n\
       zero-pos : (n : ℕ) → isZero n ≡ true → ℕ\n\
       zero-pos zero _ = zero\n\
       +zero : (n : ℕ) → n + zero ≡ n\n\
       +zero zero = refl\n\
       +zero (suc n) with n + zero | +zero n\n\
       ... | _ | refl = refl\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "W%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 2, in order:
     [A]ccepted or [R]ejected. Most rejections are CoverageIssue; the others
     are TerminationIssue, UnequalTerms, MissingWithClauses, ParseError, and
     MissingDefinitions. agx agrees on every case. *)
  let agda =
    "ARRRRARAARRARAAARRRARRRAARRRRRARAARAARRRRRRAARAAAAARAAAAARRARRRRRRRRRRAARRAARRRRRRRRAARRARRRRRRRRRRAARARAARAARARRARRRRAAARAAARRRRRARRAARRRRRARRRAARAARRRARRRAAAARRARRRRARRRRAAAARARRAARRRAARARARRARRAAAARAAARRAARARAAARRRRRRRRAAAARARRRARRRRRARRRRARRARAARARARAARAAARRAAARRARRRRAARAARARARRARRAAARARARRRARAARRARRRRAARAAARRRARRRAARRRARRAAAARAARRARARAAARARAAAAAAAARARRAARRAARARRRRAAAARRRRRRAAAAAAARARAAARRRRAARARRARRARRRRRRRARRARRAAAARAARAAARARRAAARRARRRRAAARRAAAAAAAAARRRRARARRRARARRRAARRAARARRRRRRARARARRRRAAAARARARRRARRRRARRRARRRARRRRARAAARRRAARRRARRARRRRRAAAAAARARRRRRRRRAAARAARRRRRRAAARAAARARRRAARRRRAARAAAARRRRAARRARAAAARRRRRRRAARRRAAAAARARARRAARRRRRARARARRRRRRARAAAARRRAARRRARARRAARRARRRRRRRRRRRARRAARRRRRARRAARAAAARAARRARARRRRRRAARRRRRRARRARRRRAARRRAAARRAAAARARARARAAAARARARRAAAARARARRRRRRARRAARRRRAAARRARRRRAARRARARAAARRRRRRARRRRRRARRRARARRRARRRARARRAAAARRRRARRAARRRRAAAAARAARARRRRRAARRAAAAARRARRARRRRRRRAAAARAARRRRRRRRAARRARARARRARRARRRARRARRARRRARARAAARARRARRRRARRRAAARRAARAAAAAARRRRRAAAAARRAARRRARRAARRRRRARRRARAAAAAARRARAAARRARAAARRRRARRRRRRARAARRRRARARRRRARRRARRRARRRRRAARRARRARARRAARRRRRRRRARAARRRRRRAAAAAAAARRAARAARARRRRRARARAARAAARRAAAARAARRRARRRRRRAARARRRARRAAARRRAAAARRARARAARRAARARRRRRRRRAAARRAARARARAARRAARAAAARRAARARARAAAAAARRARARARRAARRRRRAARRRARRRRRAARAARRRAARARRRRRARRARRAARARRARRARARRARAAARARAARAARRRRAAARRAARARRARRRAARRRRRRAAARRRARARAAARAARRRARAAAAAAAARARRRRAARRARRARRRARRRRARARAARARAARRARRRARRARRRRARAARRARAARRRARARAARRRAARRRRRRARRARARARRRRRARRRARRRRRARAARARRRAARRRRRRARRARRRRRARAAAAARARRRRAARAARAARRRRRARRARRRAAARRAARARAAARARRRRRARRARRRARRRRRARARRRRRRARRRRRRRAARARRRARRAAARRRAARRARRRRARRARARARRRARRARARARARRRAARAAAAAAAAAARRRRRRRRARRRRRRRRRAARARAARRRRRRARRRAAARRRARARRARAARRARRAARRAARRRRRRRARRARRRAARARARAARARRRARRRARRAAAAARRAARARRRARARARAARRAARRRRRRARRARAARAARRAARRARARRRRRRRRAARRAAAARAAAARRRRAARRRARAAAARRRRRAARAARRRRAARRARRRARRRARRAAARRRARRRRARRARAARRARRARRARRRARRRRRAAARRRAARRAARRARARAARARRRRARRRRRRARRAARARAARARARRRRRARARRAAARAARRAAARRARRAARARRARARAAARARAARARARAARARRARAARRARAARRAAARARRARRAAARRARRAAAAAARRRRAARRRARRRRARRRRRAAARRRAARRARARRAARRRARARAARRRRRARRRAARRARAAAARARAAAAAARARRAAAAARAARRARRARRAAAAARARRRRRARRAARRARRAARRRRARAARRRRRRAAARARARAAAAAARRARRRRAAARRAAARRRARAAARARRARARAARAAAARRARRARARRRARRAARARARRAAAARAARAAAARRRRAARRRRRAAAARAARARRRRAARRRARRRRRARRRARARRARARRAARRRRRRARRRRRARRRRRRARRARARRRRAARRRRARRAAAAARRRRAAAAARARARAARRRRRRRAAARARRRRRRARARRARRRRRARRRARAARRRAARRRRRRRARRRRAAARAARRARRARRRAARRARAARRAAAARRRAARARRARRRARRRRRRRRARRRRRARAAARRAAAAAARRRARRRRAARARARRRAAAAARRRRRRRARRARRRRRAARAAAARRRRARRAAARAARARARARRRRRARRRRRAARRARRRARRAARARRAARRRAAARAAARRRRRRRRARARRARRARRARRRARRRARAARRRAAARRAARRAAAAAARRARRARRAAARAARRARAAAARARRRRRRAARRRRARARARRRRRRAARARARRARRRRRAARRRRRRARARARRARRRARRAARAAAAARRARRRRRAAARRRARAARARRRRARAARRRAARRARAARRRARRRRAAARAAAARRRRRRRARARARRRARARAARAAARRRARRRRRARARRRAAAAAARRRRRARRRRRAAARAAARRRRRARRAARAAAARRRRRARRRRRAARRRARARARARARRARRARRARAAARAAARAARRRRAAAARRARARRARAARAARRRARRRRRARARRARRRARRRRRARRRARRRRARRRARARRARAARRRRRAARRARAAARRAARAAARRRARRAA"
  in
  it
    "should decide generated with and copattern definitions as pinned Agda does"
    (fun () ->
      let cases = cases 2 3000 in
      Test.equal_string ~expected:"9d9fef92d31557951157b7d78b00b245"
        (Digest.to_hex
           (Digest.string (String.concat "\000" (List.map snd cases))));
      let disagree = ref [] in
      List.iteri
        (fun i (name, body) ->
          let actual = verdict name body in
          if actual <> agda.[i] then
            disagree :=
              Printf.sprintf "W%d: agx %c, Agda %c\n%s" i actual agda.[i] body
              :: !disagree)
        cases;
      match List.rev !disagree with
      | [] -> ()
      | first :: _ as all ->
          Test.failf "%d cases disagree; the first:\n%s" (List.length all) first);
  match Sys.getenv_opt "AGX_WITH_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_WITH_SEED") in
          let count = int_of_string (Sys.getenv "AGX_WITH_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases seed count))
  | None -> ()
