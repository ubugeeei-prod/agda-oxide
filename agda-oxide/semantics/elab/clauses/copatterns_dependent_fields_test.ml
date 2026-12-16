let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should group overloaded fields across unused arguments without capture"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source ?(opened = "open Other") first second =
        Printf.sprintf
          {|open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
record Other : Set where
  field fst : Bool
%s
record Pair : Set where
  field fst snd : Nat
open Pair
pair : Nat → Nat → Bool → Pair
%s
%s
pair _ _ false = record { fst = zero ; snd = zero }
|}
          opened first second
      in
      let first = "pair n _ true .fst = n" in
      let second = "pair _ m true .snd = m" in
      accepts ~bare:true ~options (source first second);
      accepts ~bare:true ~options (source ~opened:"" first second);
      accepts ~bare:true ~options
        (source "pair n m true .fst = n" "pair n m true .snd = m");
      rejects ~bare:true ~options
        (source "pair n _ true .fst = false" second)
        "Bool !=< Nat";
      rejects ~bare:true ~options (source first "")
        "no clause defines the field snd";
      rejects ~bare:true ~options
        (source first "pair _ m true .snd = n")
        "no clause defines the field snd";
      rejects ~bare:true ~options
        (source "pair n _ true .fst = m" second)
        "not in scope: m");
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
  it "should group mixed projections on an applied constructor in a prefix hole"
    (fun () ->
      let source pattern body =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)
record Box : Set where
  constructor box
  field read : Nat
open Box using (read)
make_ : Nat → Σ Nat (λ _ → Box)
make zero = zero , box zero
fst (make suc n) = n
read (snd (make %s)) = %s
result : (n : Nat) → make suc n ≡ (n , box (suc n))
result n = refl
|}
          pattern body
      in
      accepts ~bare:true (source "suc n" "suc n");
      rejects ~bare:true (source "suc n" "n") "!=<";
      rejects ~bare:true
        (source "suc (suc n)" "suc n")
        "no clause defines the field snd";
      rejects ~bare:true
        (source "suc read" "suc read")
        "a mixed projection clause in this form");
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
  let options = Copatterns_sources_test.safe in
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
      rejects ~options (program "missing") "not in scope: missing")
