let describe, equal_int = Test.(describe, equal_int)
let accepts, definitions, rejects = Source_cases.(accepts, definitions, rejects)

let () =
  describe "definitions" @@ fun it ->
  it "should infer a pair's second component before specializing a catch-all"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let detect input fallback =
        {|
open import Agda.Builtin.Maybe using (Maybe; just)
open import Agda.Builtin.Sigma using (_,_)
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
extract : ℕ → Maybe ℕ
extract zero = just 0
extract (suc n) = just n
detect : ℕ → ℕ → ℕ
detect (suc _) o = 2
detect z o = case (extract |}
        ^ input ^ " , extract o) of λ where\n  (just 0 , just 1) → 1\n"
        ^ fallback
      in
      accepts ~options
        (detect "z" "  _ → 0\n" ^ "law : detect 0 2 ≡ 1\nlaw = refl\n");
      let reject = rejects ~options in
      reject (detect "zero" "  _ → 0\n") "cannot match on a value of type";
      reject (detect "z" "") "incomplete pattern matching";
      reject (detect "z" "  _ → _\n") "unsolved metavariable";
      reject (detect "z" "  _ → detect z o\n") "termination checking failed");
  it "should reject a catch-all whose proof depends on a previous split"
    (fun () ->
      rejects
        {|
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
Target : ℕ → Set
Target zero = zero ≡ zero
Target (suc n) = ℕ
bad : ∀ n → Target n
bad (suc n) = n
bad z = case z of λ where
  _ → refl
|}
        "!=< Target z");
  it "should keep the distinct branches sharing a pattern lambda's token"
    (fun () ->
      let branch result =
        {|
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
test : ℕ → ℕ
test = λ where
  zero → |}
        ^ result ^ "\n  n → case n of λ where\n    _ → zero\n"
      in
      accepts (branch "1" ^ "good : test zero ≡ 1\ngood = refl\n");
      rejects (branch "1" ^ "wrong : test zero ≡ 0\nwrong = refl\n") "!=<";
      rejects (branch "true") "Bool !=< Nat");
  it
    "should wait for a local path's second binder before checking its endpoints"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source ?(right = "f j") ?(use = "test") domain body =
        let result = "f ≡ (λ j → " ^ right ^ ")" in
        {|open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
outer : (f : |}
        ^ domain ^ ") → " ^ result
        ^ {|
outer f = use
  module _ where
  test : (λ i → f i) ≡ (λ j → |}
        ^ right ^ ")\n  test i j = " ^ body ^ "\n  use : " ^ result
        ^ "\n  use = " ^ use ^ "\n"
      in
      accepts ~bare:true ~options (source "I → Nat" "f j");
      accepts ~bare:true ~options (source "zero ≡ zero" "f j");
      let reject = rejects ~bare:true ~options in
      reject (source ~use:"λ i → f" "I → Nat" "f j") "too many arguments";
      reject (source "I → Nat" "zero") "at the endpoint i0";
      reject (source ~right:"zero" "I → Nat" "f j") "at the endpoint i1";
      reject (source "zero ≡ zero" "_") "unsolved metavariable");
  it "should learn a projected path family before checking a nested helper"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source field body =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
record Cat : Set₁ where
  field Hom : Set
open Cat
record Map (C : Cat) : Set where
  field fun : Hom C
open Map
c : Cat
c .Hom = Nat → Nat
f : Map c
f .fun n = n
Pair : Nat → Set
Pair n = Σ (|}
        ^ field
        ^ {|) (λ _ → Nat)
pick : Σ Nat Pair → zero ≡ zero
pick = aux where
  aux : Σ Nat _ → zero ≡ zero
  aux (n , pair) = result where
    p = fst pair
    result : zero ≡ zero
    result = |}
        ^ body ^ "\n"
      in
      let apply = "λ i → fun (p i) zero" in
      accepts ~bare:true ~options (source "f ≡ f" apply);
      rejects ~bare:true ~options (source "Nat → Map c" apply) "I !=< Nat";
      rejects ~bare:true ~options
        (source "f ≡ f" "λ i → fun (p i) (suc zero)")
        "1 != 0";
      rejects ~bare:true ~options (source "f ≡ f" "_") "unsolved metavariable");
  it "should learn a local record family before a nested constructor split"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source family use clauses =
        {|open import Agda.Builtin.Sigma
T = Σ ℕ (λ n → |} ^ family
        ^ ")\npick : T → ℕ\npick " ^ use ^ {| where
  aux : Σ ℕ _ → ℕ
|}
        ^ clauses
      in
      let first = "  aux (n , true) = n\n" in
      let both = first ^ "  aux (_ , false) = 0\n" in
      let ordinary = source "Bool" "= aux" in
      accepts ~options
        (ordinary both ^ "proof : pick (2 , true) ≡ 2\nproof = refl\n");
      accepts ~options
        (source "n ≡ 0" "= aux" "  aux (n , refl) = n\n"
        ^ "proof : pick (0 , refl) ≡ 0\nproof = refl\n");
      rejects ~options (ordinary first) "incomplete pattern matching";
      rejects ~options
        (ordinary (first ^ "  aux (_ , false) = true\n"))
        "Bool !=< Nat";
      rejects ~options
        (ordinary (first ^ "  aux (_ , false) = _\n"))
        "unsolved metavariable";
      rejects ~options (source "Bool" "_ = 0" both) "cannot match on a value";
      rejects ~options
        (source "n ≡ n" "= aux" "  aux (n , refl) = n\n")
        "cannot eliminate the reflexive equation");
  it "should auto-inline only linear bodies that drop a parameter" (fun () ->
      let options = "{-# OPTIONS --safe --auto-inline #-}\n" in
      let down =
        "down : ℕ → ℕ\ndown zero = zero\ndown (suc n) = compose suc down n\n"
      in
      let compose = "compose : {A : Set} → (A → A) → (A → A) → A → A\n" in
      let body = "compose f g = λ x → f (g x)\n" in
      let ordinary = compose ^ body in
      let fails source =
        rejects ~options (source ^ down) "termination checking failed for down"
      in
      accepts ~options (ordinary ^ down);
      rejects ~options:"{-# OPTIONS --auto-inline --no-auto-inline #-}\n"
        (ordinary ^ down) "termination checking failed for down";
      fails (ordinary ^ "{-# NOINLINE compose #-}\n");
      fails (compose ^ "compose f g = λ x → f (f (g x))\n");
      let monomorphic = "compose : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ\n" ^ body in
      fails monomorphic;
      accepts ~options
        ("module Helpers (spare : ℕ) where\n"
        ^ String.concat "\n"
            (List.map
               (fun line -> "  " ^ line)
               (String.split_on_char '\n' (monomorphic ^ down)))));
  it "should follow auto-inlined field selectors through earlier copatterns"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K --auto-inline #-}\n" in
      let source ?(pragma = "") ?(first = "zero") selector =
        {|module Selectors where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Sigma using (Σ; fst; snd)
W : Set → Set
W A = Σ A (λ _ → Nat)
F : Set → Set
F A = W (W A)
get : {A : Set} → W A → A
get x = fst x
step : {A : Set} → F A → W A
step x = fst x
both : {A : Set} → F A → A
both x = get (step x)
|}
        ^ pragma ^ selector ^ "\ntest : F Nat\nfst (fst test) = " ^ first
        ^ "\nsnd (fst test) = zero\nsnd test = use test\n"
      in
      let poly = "use : {A : Set} → F A → A\n" in
      let applied = poly ^ "use x = both x" in
      let fail ?(options = options) text =
        rejects ~bare:true ~options text "termination checking failed for test"
      in
      accepts ~bare:true ~options (source applied);
      accepts ~bare:true ~options (source (poly ^ "use = both"));
      fail ~options:"{-# OPTIONS --safe --without-K --no-auto-inline #-}\n"
        (source applied);
      fail (source ~pragma:"{-# NOINLINE both #-}\n" applied);
      fail (source "use : F Nat → Nat\nuse x = both x");
      fail (source ~first:"use test" applied));
  it "should still inspect discarded arguments and recursive bodies" (fun () ->
      let options = "{-# OPTIONS --auto-inline #-}\n" in
      rejects ~options
        "keep : ℕ → ℕ → ℕ\n\
         keep x y = x\n\
         loop : ℕ → ℕ\n\
         loop n = keep zero (loop n)\n"
        "termination checking failed for loop";
      rejects ~options "loop : ℕ → ℕ\nloop n = loop zero\n"
        "termination checking failed for loop");
  it "should infer the carrier of a local path before applying its motive"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source boundary =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
data One : Set where
  one : One
data Other : Set where
  one : Other
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
J : {A : Set} {x : A} (P : (y : A) → x ≡ y → Set) → P x refl → {y : A} (p : x ≡ y) → P y p
J P d p = primTransp (λ i → P (p i) (λ j → p (primIMin i j))) i0 d
pt : One
pt = one
law : (p : pt ≡ pt) → |}
        ^ boundary ^ "\nlaw = f where\n  f : (p : one ≡ one) → " ^ boundary
        ^ "\n  f p i = J (λ { one q → refl ≡ q }) refl p i\n"
      in
      accepts ~bare:true ~options (source "refl ≡ p");
      rejects ~bare:true ~options (source "p ≡ refl") "at the endpoint i0");
  it "should split into a fibrant function before inferring its result level"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source sort domain =
        Printf.sprintf
          {|import Agda.Primitive as P
open import Agda.Builtin.Bool using (Bool; true; false)

data Box (ℓ : P.Level) : %s ℓ where
  box : Box ℓ

use : ∀ {ℓ} → (Bool → %s → Box ℓ) → Bool
use f = true

small : Box P.lzero
small = box

test : Bool
test = use (λ { true → λ _ → small ; false → λ _ → small })
|}
          sort domain
      in
      accepts ~bare:true ~options (source "Set" "Bool");
      List.iter
        (fun s -> rejects ~bare:true ~options s "Cannot eliminate fibrant type")
        [ source "P.SSet" "Bool"; source "Set" "P.SSet" ]);
  it "should infer a local split motive before checking its fibrancy" (fun () ->
      let options = "{-# OPTIONS --safe --cubical --guardedness #-}\n" in
      let source target first rest =
        {|
open import Agda.Primitive
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
test : (f : Nat → Nat) → Nat → |}
        ^ target
        ^ {|
test f n = disc (f n) (λ _ → f n) where
  disc : ∀ m → f n ≡ m → _
  disc zero b = |}
        ^ first ^ "\n" ^ rest
      in
      let suc body = "  disc (suc _) b = " ^ body ^ "\n" in
      accepts ~bare:true ~options (source "Bool" "true" (suc "false"));
      rejects ~bare:true ~options
        (source "SSet₁" "SSet" (suc "SSet"))
        "Cannot eliminate fibrant type";
      rejects ~bare:true ~options (source "Bool" "true" "")
        "incomplete pattern matching";
      rejects ~bare:true ~options
        (source "Bool" "true" (suc "zero"))
        "Nat !=< Bool");
  it "should infer a local with-clause motive from its enclosing use" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source ?(motive = "_") target first rest =
        {|
open import Agda.Primitive
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
test : (Bool → Bool) → Bool → |}
        ^ target ^ {|
test f b = helper where
  helper : |} ^ motive
        ^ {|
  helper with f b
  ... | true = |} ^ first ^ "\n" ^ rest
      in
      let otherwise value = "  ... | false = " ^ value ^ "\n" in
      accepts ~bare:true ~options (source "Nat" "0" (otherwise "1"));
      rejects ~bare:true ~options
        (source ~motive:"SSet₁" "SSet₁" "SSet" (otherwise "SSet"))
        "Cannot eliminate fibrant type";
      rejects ~bare:true ~options
        (source "SSet₁" "SSet" (otherwise "SSet"))
        "SSet₂ !=< Set";
      rejects ~bare:true ~options (source "Nat" "0" "")
        "incomplete pattern matching";
      rejects ~bare:true ~options
        (source "Nat" "0" (otherwise "true"))
        "Bool !=< Nat";
      rejects ~bare:true ~options
        (source "Nat" "0" (otherwise "helper"))
        "termination checking failed");
  it "should check a local untyped lambda against the enclosing path" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source body =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Primitive.Cubical
|}
        ^ body
      in
      let path end_ =
        source ("p : zero ≡ " ^ end_ ^ "\np = f where\n  f = λ i → zero\n")
      in
      accepts ~bare:true ~options (path "zero");
      rejects ~bare:true ~options (path "suc zero") "0 != 1";
      rejects ~bare:true ~options
        (source "f : I → Nat\nf i = zero\np : zero ≡ zero\np = f\n")
        "I → Nat !=<";
      rejects ~bare:true ~options
        (source "p : zero ≡ zero\np i = zero where\n  f = λ i → ?\n")
        "unsolved");
  it "should check both nested point endpoints after terminating the recursor"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let count left right value =
        {|open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

data T : Set where
  leaf : T
  node : T → T
  step : (x : T) → |}
        ^ left ^ " ≡ " ^ right
        ^ {|

count : T → Nat
count leaf = zero
count (node x) = suc (count x)
count (step x i) = |}
        ^ value ^ "\n"
      in
      let twice = "node (node x)" and two = "suc (suc (count x))" in
      accepts ~options ~bare:true (count twice twice two);
      let reject = rejects ~options ~bare:true in
      reject (count twice twice "suc (count x)") "at the endpoint i0";
      reject (count twice "node x" two) "unsolved constraint";
      reject (count "node x" twice two) "unsolved constraint";
      reject (count twice twice "suc (suc zero)") "unsolved constraint";
      reject
        (count twice twice "suc (suc (count (step x i)))")
        "termination checking failed";
      reject (count twice twice "suc (suc _)") "unsolved metavariable");
  it "should infer a forward signature from a later clause of its mutual block"
    (fun () ->
      let declarations = "f : _ → Bool\ng : ℕ → Bool\n" in
      accepts (declarations ^ "f _ = true\ng n = f n\n");
      accepts
        (declarations ^ "h : ℕ → Bool\nf _ = true\nh _ = true\ng n = f n\n");
      rejects (declarations ^ "f _ = true\ng n = f (f n)\n") "Nat !=< Bool");
  it "should wait for the split that makes a projected argument neutral"
    (fun () ->
      let source target proof clauses =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)

subst : ∀ {x y : Nat} → (P : Nat → Set) → x ≡ y → P x → P y
subst P refl p = p
postulate R : Nat → Nat → Set

mutual
  go : Nat → Σ Nat (λ _ → Nat)
  f : (k n : Nat) → fst (go k) ≡ 0 → R n (fst (go k)) → R n %s
  f k n eq r = subst (λ x → R _ x) eq %s
  %s
|}
          target proof clauses
      in
      let split = "go 0 = 0 , 0\n  go (suc k) = go k" in
      accepts ~bare:true (source "0" "r" split);
      let reject = rejects ~bare:true in
      reject (source "0" "r" "go k = 0 , 0") "unsolved metavariable";
      reject (source "0" "_" split) "unsolved metavariable";
      reject (source "1" "r" split) "!=<";
      reject
        (source "0" "r" "go 0 = 0 , 0\n  go (suc k) = go (suc k)")
        "termination checking failed");
  it
    "should require signature and body holes to be solved before leaving the \
     block" (fun () ->
      let rejects_open source = rejects source "unsolved metavariable" in
      rejects_open "f : _ → Bool\ng : ℕ → Bool\nf _ = true\ng n = true\n";
      rejects_open "f : _ → Bool\ng : ℕ → Bool\nf _ = _\ng n = f n\n";
      rejects_open "f : _ → Bool\nf _ = true\ng : ℕ → Bool\ng n = f n\n");
  it "should use captured evidence only inside a dotted let value" (fun () ->
      let local body =
        "ignore : .ℕ → ℕ\nignore _ = zero\nf : .ℕ → ℕ\nf x = " ^ body ^ "\n"
      in
      accepts (local "let .p : ℕ; p = suc x in ignore p");
      accepts (local "let .p : ℕ; p = let q : ℕ; q = suc x in q in ignore p");
      accepts (local "let .p : .ℕ → ℕ; p y = suc x in ignore (p x)");
      rejects (local "let .p : ℕ; p = suc x in p") "p is declared irrelevant";
      List.iter
        (fun body -> rejects (local body) "x is irrelevant")
        [
          "let .p : ℕ; p = suc x in suc x";
          "let .p : ℕ; p = suc x; q : ℕ; q = suc x in ignore p";
          "let p : ℕ; p = suc x in ignore p";
          "ignore p\n  where\n    .p : ℕ\n    p = suc x";
        ];
      rejects ".f : .ℕ → ℕ\nf x = suc x\n" "x is irrelevant");
  it "should preserve new irrelevant binders and captured erasure" (fun () ->
      let local body =
        "ignore : .ℕ → ℕ\nignore _ = zero\nf : .ℕ → ℕ\nf x = let .p : .ℕ → ℕ; "
        ^ body ^ " in ignore (p x)\n"
      in
      rejects (local "p y = suc y") "y is irrelevant";
      rejects (local "p = λ y → suc y") "y is irrelevant";
      rejects ~options:"{-# OPTIONS --erasure #-}\n"
        "ignore : .ℕ → ℕ\n\
         ignore _ = zero\n\
         f : (@0 x : ℕ) → ℕ\n\
         f x = let .p : ℕ; p = suc x in ignore p\n"
        "[VariableIsErased]");
  it "should check erased definitions in compile-time mode" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      accepts ~options
        {|
@0 spec : (@0 n : ℕ) → ℕ
spec n = helper
  where helper : ℕ
        helper = n

postulate @0 P : ℕ

@0 uses : ℕ
uses = P
|};
      rejects ~options
        "@0 g : ℕ\ng = 1\n\nf : ℕ\nf = h\n  where h : ℕ\n        h = g\n"
        "[DefinitionIsErased]";
      (* A variable declared [@0] becomes an erased argument of what uses
         it, so it may appear only where nothing runs. *)
      let variable = "variable\n  @0 n : ℕ\n" in
      accepts ~options
        (variable
       ^ "data Vec (A : Set) : ℕ → Set where\n\
         \  [] : Vec A zero\n\
         \  _∷_ : A → Vec A n → Vec A (suc n)\n\
          size : Vec ℕ n → ℕ\n\
          size [] = zero\n\
          size (_ ∷ xs) = suc (size xs)\n\
          erasedSize : {@0 m : ℕ} → Vec ℕ m → ℕ\n\
          erasedSize = size\n");
      rejects ~options
        (variable ^ "leak : n ≡ n → ℕ\nleak {n} _ = n\n")
        "[VariableIsErased]";
      rejects ~options
        (variable ^ "module M (p : n ≡ n) where\n  leak : ℕ\n  leak = n\n")
        "[VariableIsErased]");
  it "should infer a let function's missing type from its binders and use"
    (fun () ->
      let local body use =
        "f : ℕ → ℕ\nf n = let g : _; g " ^ body ^ " in " ^ use ^ "\n"
      in
      accepts (local "x = suc x" "g n" ^ "ok : f 2 ≡ 3\nok = refl\n");
      accepts (local "x = x" "g n");
      accepts (local "x y = x + y" "g n n");
      accepts (local "{x} = suc x" "g {n}");
      rejects (local "x = x" "1") "unsolved metavariable";
      rejects (local "x = g x" "g n") "not in scope: g";
      rejects (local "x = suc x" "g true") "Bool !=< Nat";
      rejects (local "x = true" "g n") "Bool !=< Nat");
  it "should use each let definition in the very next binding" (fun () ->
      let source =
        {|
record Pair : Set where
  constructor pair
  field first second : ℕ

from-pattern : ℕ → ℕ
from-pattern x =
  let pair x _ = pair (suc x) zero
      pair next _ = pair x zero
  in next

from-name : ℕ → ℕ
from-name x =
  let x = suc x
      next = x
  in next
|}
      in
      Source_cases.accepts
        (source
       ^ {|
pattern-proof : from-pattern 4 ≡ 5
pattern-proof = refl
name-proof : from-name 4 ≡ 5
name-proof = refl
|}
        );
      Source_cases.rejects
        (source ^ "wrong : from-pattern 4 ≡ 4\nwrong = refl\n")
        "!=<");
  it "should keep a pattern variable visible inside its typed replacement"
    (fun () ->
      let source =
        {|
increment : ℕ → ℕ
increment x =
  let x : ℕ
      x = suc x
      y = x
  in y
|}
      in
      accepts (source ^ "good : (n : ℕ) → increment n ≡ suc n\ngood n = refl\n");
      rejects (source ^ "bad : increment 0 ≡ 0\nbad = refl\n") "!=<";
      rejects "f : Bool → ℕ\nf x = let x : ℕ\n          x = suc x\n      in x\n"
        "Bool !=< Nat");
  it "should use the preceding let value when rebinding its name" (fun () ->
      let local lines value =
        "v : ℕ\nv = let "
        ^ String.concat "\n        " lines
        ^ "\n    in " ^ value ^ "\n"
      in
      let two lines value =
        accepts (local lines value ^ "proof : v ≡ 2\nproof = refl\n")
      in
      two [ "x = 1"; "x = suc x" ] "x";
      two [ "x = 0"; "x = suc x"; "old = x"; "x = suc x" ] "suc old";
      two [ "x = 1"; "x : ℕ"; "x = suc x" ] "x";
      two [ "f x = x"; "f x = suc (f x)" ] "f 1";
      two [ "f : ℕ → ℕ"; "f x = x"; "f : ℕ → ℕ"; "f x = suc (f x)" ] "f 1";
      rejects (local [ "x = x"; "x = 2" ] "x") "not in scope: x";
      rejects
        (local [ "x : ℕ"; "x : ℕ"; "x = 1" ] "x")
        "duplicate definition of x";
      rejects
        (local [ "x : ℕ"; "x = 1"; "x = suc x" ] "x")
        "not a valid let binding";
      rejects
        (local [ "x = 1"; "x = suc x" ] "x" ^ "bad : v ≡ 1\nbad = refl\n")
        "!=<");
  it "should infer a let pattern's parameters from its use" (fun () ->
      let declarations =
        {|
open import Agda.Builtin.Sigma

select : ∀ {A : Set} → Σ (A → A) (λ _ → ℕ)
select = (λ x → x) , 0
|}
      in
      accepts
        (declarations
       ^ {|
run : ℕ → ℕ
run n = let f , _ = select in f n

checked : run 42 ≡ 42
checked = refl
|}
        );
      rejects
        (declarations ^ {|
unused : ℕ
unused = let f , _ = select in 0
|})
        "unsolved metavariable");
  it "should infer an argument-free definition in its own where block"
    (fun () ->
      let local rhs declarations =
        "f : ℕ → ℕ\nf n = " ^ rhs ^ " where\n  q = t where\n    " ^ declarations
        ^ "\n"
      in
      accepts (local "q" "t = suc n" ^ "proof : f 2 ≡ 3\nproof = refl\n");
      accepts "q = t where\n  t = suc 2\nproof : q ≡ 3\nproof = refl\n";
      rejects (local "t" "t = suc n") "not in scope: t";
      let duplicate = "duplicate definition of q" in
      rejects "q = q where\n  q = 0\n" duplicate;
      rejects "q = q module Here where\n  q = 0\n" duplicate;
      rejects "f : ℕ\nf = q where\n  q = q where\n    q = 1\n" duplicate;
      rejects (local "q" "t : ℕ") "missing definition of t";
      rejects (local "q" "t = true") "Bool !=< Nat";
      rejects (local "q" "t = f n") "termination checking failed for f";
      rejects "q = 0 where\n  unused : ℕ\n  unused = true\n" "Bool !=< Nat";
      rejects "q x = t where\n  t = x\n" "missing type signature for q";
      rejects
        "f : ℕ\nf = let q = t module Here where\n          t = 2\n    in q\n"
        "not a valid let binding";
      rejects
        {|f : ℕ
f = let q = t where
          t = 2
    in q
|}
        "not a valid let binding");
  let where_blocks_see_the_clause's_variables () =
    accepts
      {|
f : ℕ → ℕ → ℕ
f m n = helper + helper
  where
  helper : ℕ
  helper = m * n
a : f 2 3 ≡ 12
a = refl
g : ℕ → ℕ
g zero = base
  where
  base = 7
g (suc n) = n
b : g 0 ≡ 7
b = refl
|};
    (* A where block belongs to one clause only. *)
    rejects {|
g : ℕ → ℕ
g zero = base
  where
  base = 7
g (suc n) = base
|}
      "not in scope: base"
  in

  let local_signature =
    {|
data Witness (A : Set) : Set where
  witness : A → Witness A

Claim : {A : Set} → Witness A → Set
Claim value = ℕ
|}
  in
  it "should ensure that a signature needs a definition and the reverse"
    (fun () ->
      rejects "f : ℕ → ℕ\n" "missing definition of f";
      rejects "f : ℕ\ng : ℕ\ng = 0\n" "missing definition of f";
      rejects "f zero = 0\n" "missing type signature for f";
      rejects "f : ℕ → ℕ\nf n = n\ng n = n\n" "missing type signature for g");
  it
    "should ensure that a definition without a signature takes the inferred \
     type" (fun () ->
      accepts
        {|
two = suc (suc zero)
a : two ≡ 2
a = refl
ℕ′ = ℕ
b : ℕ′
b = two
|};
      rejects "two = suc (suc zero)\nb : Bool\nb = two\n" "!=<");
  it "should ensure that clauses of a function are contiguous" (fun () ->
      rejects {|
f : ℕ → ℕ
f zero = 0
g : ℕ
g = 1
f (suc n) = n
|}
        "incomplete pattern matching");
  it "should ensure that anonymous definitions are checked and not named"
    (fun () ->
      equal_int ~expected:1 (definitions "_ : 1 + 1 ≡ 2\n_ = refl\n" - 1);
      accepts "_ : ℕ\n_ = 0\n_ : Bool\n_ = true\n";
      rejects "_ : 1 + 1 ≡ 3\n_ = refl\n" "!=<";
      rejects "_ : ℕ\n" "missing definition");
  it "should ensure that where blocks see the clause's variables"
    where_blocks_see_the_clause's_variables;
  it "should infer local types from the enclosing clause" (fun () ->
      accepts
        (local_signature
       ^ {|
use : Witness ℕ → _
use value = helper value 0
  where
  helper : ∀ value (claim : Claim value) → ℕ
  helper (witness _) claim = claim

other : Witness ℕ → ℕ
other value = helper value 0
  module Named where
    helper : ∀ value (claim : Claim value) → ℕ
    helper (witness _) claim = claim

exported : Named.helper (witness 0) (witness 0) 1 ≡ 1
exported = refl

separate : Witness Bool → ℕ
separate value = helper value 0
  where
  helper : ∀ value (claim : Claim value) → ℕ
  helper (witness _) claim = claim
|}
        );
      accepts {|
use : ℕ → ℕ
use n = here n
  where
  here = λ x → x
|});
  it "should reject local types that the enclosing clause leaves open"
    (fun () ->
      rejects
        (local_signature
       ^ {|
unused : Witness ℕ → ℕ
unused value = 0
  where
  helper : ∀ value (claim : Claim value) → ℕ
  helper (witness _) claim = claim
|}
        )
        "unsolved metavariable";
      rejects
        (local_signature
       ^ {|
unused : Witness ℕ → ℕ
unused value = 0
  module Unused where
    helper : ∀ value (claim : Claim value) → ℕ
    helper (witness _) claim = claim
|}
        )
        "unsolved metavariable";
      rejects {|
bad : ℕ
bad = helper
  where
  helper : ℕ
  helper = _
|}
        "unsolved metavariable");
  it "should split a local signature's hole after the enclosing use fixes it"
    (fun () ->
      let source list body =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K #-}
module test where
data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A
infixr 5 _∷_
data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)
infix 4 _∈_
first : {A : Set} {x y z : A} → x ∈ %s → x ∈ %s
first {y = y} {z = z} m = %s
  where
    go : _ ∈ %s → _ ∈ %s
    go here = here
    go (there ())
|}
          list list body list list
      in
      accepts ~bare:true (source "y ∷ []" "go m");
      rejects ~bare:true
        (source "y ∷ z ∷ []" "go m")
        "this pattern is not absurd: the constructor here applies";
      rejects ~bare:true (source "y ∷ []" "m")
        "cannot decide whether the constructor here applies");
  it "should ensure that a recursive call under applied lemmas is checked"
    (fun () ->
      (* While a function is being defined its own calls are stuck. A lemma
     applied to such a call is stuck on it too, and stays so until the
     definition is complete. *)
      accepts
        {|
sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl
cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl
trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q
+-identityʳ : ∀ n → n + 0 ≡ n
+-identityʳ zero = refl
+-identityʳ (suc n) = sym (cong suc (sym (+-identityʳ n)))
+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = trans refl (trans (cong suc (+-suc m n)) refl)
|});
  it "should ensure that postulates and generalizable variables are declared"
    (fun () ->
      accepts {|
postulate
  A : Set
  a : A
  f : A → A
x : A
x = f (f a)
|};
      accepts
        {|
variable
  B : Set
  n : ℕ
id : B → B
id x = x
one : id 1 ≡ 1
one = refl
|});
  it "should reject a definition resumed after another declaration" (fun () ->
      rejects "f : ℕ\nf = 0\ng : ℕ\ng = 0\nf = 1\n" "duplicate definition of f");
  it "should read an unsigned let function as a lambda" (fun () ->
      accepts
        {|
record Pair : Set where
  constructor pair
  field first second : ℕ

open import Agda.Builtin.Sigma using (Σ; _,_)

sum : ℕ
sum =
  let add _ a = a + 1
      shift {n} m = n + m
      both (pair a b) = a + b
      pick ⦃ n ⦄ = n
      split (a , b) = a * b
  in add zero 1 + shift {2} 3 + both (pair 4 5)
     + pick ⦃ 6 ⦄ + split (7 , 8)

proof : sum ≡ 78
proof = refl
|};
      rejects "x : ℕ\nx = let f zero = 1 in f 0\n"
        "a let-bound function can match only on a record constructor";
      rejects "x : ℕ\nx = let f {n = m} = m in f {n = 1}\n"
        "not a valid let binding";
      rejects "x : ℕ\nx = let f x = f x in f 0\n" "not in scope: f";
      rejects
        {|
record P : Set where
  constructor _,_
  field first second : ℕ
infixr 5 _,_
infixr 4 _⊕_
_⊕_ : ℕ → ℕ → ℕ
a ⊕ b = a
x : ℕ
x = let a ⊕ b , c = a in 0
|}
        "not a valid let binding";
      rejects "x : ℕ\nx = let f x = 1 in f\n" "!=<");
  it "should reject constructor matching in adjacent inferred lets" (fun () ->
      rejects "x : ℕ\nx = let f zero = 1\n        f (suc n) = n\n    in f 2\n"
        "a let-bound function can match only on a record constructor")
