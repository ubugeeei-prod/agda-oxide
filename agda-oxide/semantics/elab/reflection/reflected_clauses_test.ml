let accepts, rejects = Source_cases.(accepts, rejects)

let header, run, generating, declared, identity =
  Metaprograms_sources_test.(header, run, generating, declared, identity)

let register it =
  it "should discard a failed reflected absurd argument before retrying"
    (fun () ->
      let check empty =
        let source =
          Printf.sprintf
            {|{-# OPTIONS --safe --erasure --no-projection-like #-}
module Demo where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Reflection
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
data Empty : Set where
variable
  A B : Set
run : (A → B) → A → B
run f x = f x
v : {A : Set} → A → Arg A
v = arg (arg-info visible (modality relevant quantity-ω))

refute : Nat → Term
refute i = def (quote run)
  (v (pat-lam (absurd-clause [] (v (absurd 0) ∷ []) ∷ []) []) ∷ v (var i []) ∷ [])
attempt : Term → TC ⊤
attempt h = catchTC (unify h (refute 1)) (unify h (refute 0))
abort : {@0 @(tactic attempt) p : Empty} → Nat → A
abort {p = ()} n
data M (A : Set) : Set where
  none : M A
  just : A → M A
Live : {A : Set} → M A → Set
Live none = %s
Live (just _) = ⊤
test : (q : M A) → @0 {Live q} → A
test none = abort 1
test (just x) = x
|}
            empty
        in
        Check.run (Source.of_string source)
      in
      (* Only the second trial has an empty domain. The first must not
         leave another auxiliary pattern lambda in the checked module. *)
      let result = Result.get_ok (check "Empty") in
      Test.assert_eq ~expected:12 (Check.declarations result);
      Test.assert_eq ~expected:Check.Typing
        (Result.get_error (check "Nat")).kind);
  it "should substitute a split constructor in an excluded goal family"
    (fun () ->
      let source =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
F : Bool → Set
F b = Nat
inspect : Term → TC Term
inspect (def (quote F) (arg _ (con (quote %s) []) ∷ [])) = returnTC (lit (nat 1))
inspect _ = typeError (strErr "wrong constructor" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = bindTC (withReduceDefs (false , quote F ∷ [])
    (bindTC (inferType h) λ t → bindTC (reduce t) λ u → inspect u)) (unify h)
answer : (b x : Bool) → F b
answer false x = solve
answer true x = 0
|}
      in
      accepts ~bare:true (source "false");
      rejects ~bare:true (source "true") "wrong constructor");
  it "should substitute a pair's first argument in the reflected path goal"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source first =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Sigma
v : Term → Arg Term
v = arg (arg-info visible (modality relevant quantity-ω))
inspect : Term → Term → TC ⊤
inspect h (def (quote _≡_) (_ ∷ _ ∷ arg _ (def (quote _+_) (arg _ (var 0 []) ∷ arg _ (lit (nat 2)) ∷ [])) ∷ _ ∷ [])) =
  unify h (lam visible (abs "i" (def (quote _+_) (v (var 1 []) ∷ v (lit (nat 2)) ∷ []))))
inspect _ _ = typeError (strErr "unexpected boundary" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote _+_ ∷ [])
    (bindTC (inferType h) (inspect h))
Pair : Nat → Set
Pair n = Σ Nat (λ k → n + k ≡ n + k)
result : (n : Nat) → Pair n
result n = %d , solve
|}
          first
      in
      accepts ~options ~bare:true (source 2);
      rejects ~options ~bare:true (source 3) "unexpected boundary");
  it "should preserve both endpoints when checking an excluded sum in a path"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source endpoint =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Sigma
P = PathP
Eq : (A : Set) → A → A → Set
Eq A x y = P (λ _ → A) x y
v : Term → Arg Term
v = arg (arg-info visible (modality relevant quantity-ω))
inspect : Term → Term → TC ⊤
inspect h t@(def (quote PathP) (_ ∷ _ ∷ arg _ x ∷ arg _ y ∷ [])) =
  bindTC (unify t (def (quote Eq) (v (def (quote Nat) []) ∷ v x ∷ v %s ∷ [])))
    λ _ → noConstraints (unify h (lam visible (abs "i" x)))
inspect _ _ = typeError (strErr "unexpected path" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote _+_ ∷ quote _*_ ∷ [])
    (bindTC (inferType h) λ t → bindTC (reduce t) (inspect h))
example : 1 + 2 ≡ 1 + 2
example = solve
|}
          endpoint
      in
      accepts ~options ~bare:true (source "y");
      rejects ~options ~bare:true (source "(lit (nat 3))")
        "restricted definition reduction outside a fresh goal");
  it "should preserve hidden and visible operands after a reduced projection"
    (fun () ->
      let source argument =
        Printf.sprintf
          {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
record Ord (A : Set) : Set₁ where
  no-eta-equality
  field rel : {x : A} → A → Set
pick : Term → Term → TC ⊤
pick h (def (quote Ord.rel) (arg _ _ ∷ arg _ _ ∷ arg (arg-info hidden _) x ∷ arg (arg-info visible _) y ∷ [])) =
  unify h %s
pick _ _ = typeError (strErr "expected relation" ∷ [])
macro
  extract : Set → Term → TC ⊤
  extract A h = bindTC (quoteTC A) λ t → bindTC (reduce t) (pick h)
test : (P : Ord Nat) (x y : Nat) → extract (Ord.rel P {x} y) ≡ y
test P x y = refl
|}
          argument
      in
      accepts ~bare:true (source "y");
      rejects ~bare:true (source "x") "!=<");
  it "should stop reducing a partial alias at an excluded family" (fun () ->
      let source name n =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool using (false; true)
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
F : Nat → Set → Set
F n A = Nat
G : Set → Set
G = F 3
observe : Term → Term → TC ⊤
observe h (def (quote F) (arg _ n ∷ arg _ _ ∷ [])) = unify h n
observe _ _ = typeError (strErr "unexpected family" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote %s ∷ []) (bindTC (inferType h) λ t →
    bindTC (reduce t) (observe h))
result : (A : Set) → G A
result A = solve
open import Agda.Builtin.Equality
test : result Nat ≡ %d
test = refl
|}
          name n
      in
      accepts ~bare:true (source "F" 3);
      rejects ~bare:true (source "F" 4) "!=";
      rejects ~bare:true (source "G" 3) "unexpected family");
  it "should keep the parent arguments separate from a split field index"
    (fun () ->
      let source =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
data Box : Set where
  box : Bool → Box
F : Box → Nat → Set
F b n = Nat
record R (n : Nat) : Set where
  field
    k : Nat
    witness : {x : Box} → F x k
inspect : Term → TC Term
inspect (def (quote F) (arg _ (con (quote %s) (arg _ (var 0 []) ∷ [])) ∷ arg _ (def (quote R.k) _) ∷ [])) = returnTC (lit (nat 1))
inspect _ = typeError (strErr "wrong constructor" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = bindTC (withReduceDefs (false , quote F ∷ [])
    (bindTC (inferType h) λ t → bindTC (reduce t) λ u → inspect u)) (unify h)
answer : (p : Σ Nat (λ _ → Nat)) → R (fst p)
answer (n , k) = go where
  go : R n
  go .R.k = k
  go .R.witness {box x} = solve
|}
      in
      accepts ~bare:true (source "box");
      rejects ~bare:true (source "false") "wrong constructor");
  it "should retain the family, parameter and earlier field of a copattern goal"
    (fun () ->
      let source ?(eta = "")
          ?(definition = "result n .R.k = n\nresult n .R.witness = solve")
          argument =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool using (false; true)
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
F : Nat → Nat → Set
F n x = Nat
record R (n : Nat) : Set where
%s  field
    k : Nat
    witness : (x : Nat) → F n k
proof : Nat → Nat
proof x = x
observe : Term → Term → TC ⊤
observe h (pi _ (abs _ (def f
  (arg _ (%s) ∷ arg _ (def (quote R.k) _) ∷ [])))) with primQNameEquality f (quote F)
... | true = unify h (def (quote proof) [])
... | false = typeError (strErr "unexpected family" ∷ [])
observe _ _ = typeError (strErr "unexpected family" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote F ∷ []) (bindTC (inferType h) λ t →
    bindTC (reduce t) (observe h))
result : (n : Nat) → R n
%s
|}
          eta argument definition
      in
      let local ?eta index argument =
        let definition =
          Printf.sprintf
            {|result n = go where
  go : R %s
  go .R.k = n
  go .R.witness = solve|}
            index
        in
        source ?eta ~definition argument
      in
      accepts ~bare:true (source "var 1 []");
      rejects ~bare:true (source "var 0 []") "unexpected family";
      let lazy_field = local ~eta:"  no-eta-equality\n" "n" in
      accepts ~bare:true (lazy_field "var 1 []");
      rejects ~bare:true (lazy_field "var 0 []") "unexpected family";
      accepts ~bare:true
        (local "_" "meta _ (arg (arg-info visible _) (var 1 []) ∷ [])");
      rejects ~bare:true (local "_" "var 1 []") "unexpected family");
  it "should apply the parent only to the slots before hidden field arguments"
    (fun () ->
      let source eta index =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool using (false; true)
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
F : Nat → Nat → Set
F n x = Nat
record R (n : Nat) : Set where
%s  field
    k : Nat
    witness : {x y : Nat} → F x k
observe : Term → Term → TC ⊤
observe h (def f
  (arg _ (var %d []) ∷ arg _ (def (quote R.k)
    (arg _ _ ∷ arg _ (def _ (arg _ (var 2 []) ∷ [])) ∷ [])) ∷ [])) with primQNameEquality f (quote F)
... | true = unify h (con (quote zero) [])
... | false = typeError (strErr "unexpected family" ∷ [])
observe _ _ = typeError (strErr "unexpected family" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote F ∷ []) (bindTC (inferType h) λ t →
    bindTC (reduce t) (observe h))
result : (n : Nat) → R n
result n .R.k = n
result n .R.witness {x} {y} = solve
|}
          eta index
      in
      List.iter
        (fun eta ->
          accepts ~bare:true (source eta 1);
          rejects ~bare:true (source eta 0) "unexpected family")
        [ ""; "  no-eta-equality\n" ]);
  it "should preserve clause indices through nested pattern lambdas" (fun () ->
      let source index answer =
        generating
        ^ {|
pick : ℕ → ℕ → ℕ → ℕ
pick = unquote λ h → unify h
  (pat-lam (clause (("x" , vArg natT) ∷ []) (vArg (var 0) ∷ [])
    (lam visible (abs "y"
      (pat-lam (clause (("x" , vArg natT) ∷ []) (vArg (var 0) ∷ [])
        (var |}
        ^ index ^ {| []) ∷ []) []))) ∷ []) [])
test : pick 2 3 4 ≡ |} ^ answer
        ^ "\ntest = refl\n"
      in
      accepts (source "0" "4");
      accepts (source "1" "3");
      accepts (source "2" "2");
      rejects (source "2" "4") "!=";
      rejects (source "3" "2") "out of scope");
  it "should preserve live solutions across a clean commit" (fun () ->
      accepts
        (run
           "bindTC (unify h (lit (nat 8))) λ _ → bindTC commitTC λ _ → commitTC"
        ^ "ok : x ≡ 8\nok = refl\n");
      accepts
        (run
           "catchTC (bindTC (unify h (lit (nat 1))) λ _ → bindTC commitTC λ _ \
            → typeError []) (unify h (lit (nat 2)))"
        ^ "ok : x ≡ 2\nok = refl\n"));
  it "should reject a commit after declaring or defining a function" (fun () ->
      let error = "Cannot use commitTC after declaring new definitions" in
      rejects
        (generating ^ declared "out" ^ "catchTC commitTC (returnTC tt)\n")
        error;
      rejects
        (generating ^ "out : ℕ → ℕ\nunquoteDef out = bindTC (defineFun out "
       ^ identity ^ ") λ _ → commitTC\n")
        error);
  let check_swap generator call =
    let options = "{-# OPTIONS --cubical #-}\n" in
    let swap inverse =
      header
      ^ {|
open import Agda.Builtin.Sigma
record Back {A B : Set} (f : A → B) : Set where
  no-eta-equality
  field inverse : B → A
Pair : Set → Set → Set
Pair A B = Σ (A → B) Back
|}
      ^ generator
      ^ {|
module Swap (E : Set) (G Q : E → Set) (P : (e : E) → G e → Q e → Set) where
  Source = Σ (Σ E G) λ eg → Σ (Q (fst eg)) λ q → P (fst eg) (snd eg) q
  Target = Σ (Σ E Q) λ eq → Σ (G (fst eq)) λ g → P (fst eq) g (snd eq)
  result : Pair Source Target
  result = swap
    where
    |}
      ^ call
      ^ {|
      (λ ((e , g) , (q , p)) → ((e , q) , (g , p)))
      (λ ((e , q) , (g , p)) → |}
      ^ inverse ^ ")"
      ^ {|
  ok : ∀ x → Back.inverse (snd result) (fst result x) ≡ x
  ok x = refl
|}
    in
    accepts ~options (swap "((e , g) , (q , p))");
    rejects ~options (swap "((e , q) , (g , p))") "!=<"
  in
  it "should check a reflected inverse after its local use fixes both families"
    (fun () ->
      check_swap
        {|
macro
  both : {A B : Set} → (A → B) → (B → A) → Term → TC ⊤
  both {A} {B} f g h =
    bindTC (quoteTC (Pair A B)) λ ty →
    bindTC (checkType h ty) λ _ →
    bindTC (quoteTC f) λ ff →
    bindTC (quoteTC g) λ gg →
    unify (pat-lam
      (clause [] (vArg (proj (quote fst)) ∷ []) ff
      ∷ clause [] (vArg (proj (quote snd)) ∷ vArg (proj (quote Back.inverse)) ∷ []) gg
      ∷ []) []) h
|}
        "swap = both");
  it "should infer both families before replaying generated projection clauses"
    (fun () ->
      check_swap
        {|
both : {A B : Set} → Name → (A → B) → (B → A) → TC ⊤
both {A} {B} n f g =
  bindTC (quoteTC (Pair A B)) λ ty →
  bindTC (declareDef (vArg n) ty) λ _ →
  bindTC (quoteTC f) λ ff →
  bindTC (quoteTC g) λ gg →
  defineFun n
    (clause [] (vArg (proj (quote fst)) ∷ []) ff
    ∷ clause [] (vArg (proj (quote snd)) ∷ vArg (proj (quote Back.inverse)) ∷ []) gg
    ∷ [])
|}
        "unquoteDecl swap = both swap");
  it "should compile a reflected equality split for an omitted tactic argument"
    (fun () ->
      let source body result =
        header
        ^ {|
supply : Term → TC ⊤
supply h = unify h (pat-lam (clause []
  (vArg (con (quote refl) []) ∷ []) |}
        ^ body
        ^ {| ∷ []) [])
macro
  proof = supply
Sym = ∀ {n m : ℕ} → n ≡ m → |}
        ^ result
        ^ {|
direct : Sym
direct = proof
f : {@(tactic supply) _ : Sym} → Bool → Bool
f b = b
good : f true ≡ true
good = refl
|}
      in
      let refl = "(con (quote refl) [])" in
      accepts (source refl "m ≡ n");
      rejects (source refl "suc m ≡ n") "!=<";
      rejects (source "unknown" "m ≡ n") "unsolved metavariable");
  it "should check coverage and both branches of a reflected function"
    (fun () ->
      let source value clauses answer =
        header
        ^ {|
one : Clause
one = clause [] (vArg (con (quote true) []) ∷ []) |}
        ^ value
        ^ {|
two : Clause
two = clause [] (vArg (con (quote false) []) ∷ []) (con (quote true) [])
neg : Bool → Bool
neg = unquote λ h → unify h (pat-lam (|}
        ^ clauses
        ^ {| ∷ []) [])
yes : neg false ≡ true
yes = refl
no : neg true ≡ |}
        ^ answer ^ "\nno = refl\n"
      in
      let false_term = "(con (quote false) [])" in
      accepts (source false_term "one ∷ two" "false");
      rejects (source false_term "one" "false") "incomplete pattern matching";
      rejects (source false_term "one ∷ two" "true") "!=<";
      rejects (source "(con (quote zero) [])" "one ∷ two" "false") "!=<";
      rejects (source "(var 0 [])" "one ∷ two" "false") "out of scope");
  it "should check every field of a reflected copattern lambda" (fun () ->
      let record tail =
        header
        ^ {|
record Inner : Set where
  field n : ℕ
record Outer : Set where
  field inner : Inner
        tag : ℕ
out : Outer
out = unquote λ h → unify h (pat-lam
  (clause [] (vArg (proj (quote Outer.tag)) ∷ []) (lit (nat 0))
|}
        ^ tail ^ "  ∷ []) [])\n"
      in
      let nested projection body =
        record
          ("  ∷ clause [] (vArg (proj (quote Outer.inner)) ∷ " ^ projection
         ^ " ∷ []) (" ^ body ^ ")\n")
      in
      let field = "vArg (proj (quote Inner.n))" in
      let three = "lit (nat 3)" in
      accepts
        (nested field three ^ "ok : Inner.n (Outer.inner out) ≡ 3\nok = refl\n");
      rejects (record "") "no clause defines the field inner";
      rejects (nested "vArg (proj (quote Outer.tag))" three) "is not a field";
      rejects (nested field "lit (string \"bad\")") "!=<";
      rejects
        (nested "vArg (var 0)" three)
        "unsupported: unquoting a pattern-matching lambda";
      rejects
        (nested
           "arg (arg-info hidden (modality relevant quantity-ω)) (proj (quote \
            Inner.n))"
           three)
        "unsupported: a hidden generated projection");
  it "should retain the arguments between generated projections" (fun () ->
      let nested ?(extra = "") ?(field = "Inner.value") ?(hidden = false) index
          =
        let domain, arg, operand =
          if hidden then ("{n : ℕ}", "hArg", "{5}") else ("ℕ", "vArg", "5")
        in
        generating
        ^ Printf.sprintf
            {|
record Inner : Set where
  field value : ℕ → ℕ
record Box : Set where
  field get : %s → Inner
slot : Σ String (λ _ → Arg Term)
slot = "_" , vArg natT
box : ℕ → Box
unquoteDef box = defineFun box
  (clause (%sslot ∷ slot ∷ slot ∷ [])
    (vArg (var 2) ∷ vArg (proj (quote Box.get)) ∷ %s (var 1) ∷
     vArg (proj (quote %s)) ∷ vArg (var 0) ∷ [])
    (var %d []) ∷ [])
ok : Inner.value (Box.get (box 3) %s) 7 ≡ 5
ok = refl
|}
            domain extra arg field index operand
      in
      accepts (nested 1);
      accepts (nested ~hidden:true 1);
      rejects (nested 0) "7 ≡ 5";
      rejects (nested 2) "3 ≡ 3";
      rejects (nested ~extra:"slot ∷ " 1) "Missing bindings";
      rejects (nested ~field:"Box.get" 1) "is not a field";
      rejects (nested ~field:"zero" 1) "not a field");
  it "should check generated projections in the result record" (fun () ->
      let record =
        generating
        ^ {|
record Inner : Set where
  field value : ℕ
record Outer : Set where
  field inner : Inner
        first : ℕ
out : Outer
unquoteDef out = bindTC (quoteTC ((λ (n : ℕ) → n) 4)) λ term → defineFun out
  (clause [] (vArg (proj (quote Outer.first)) ∷ []) (lit (nat 3))
|}
      in
      let nested field body =
        record
        ^ "  ∷ clause [] (vArg (proj (quote Outer.inner)) ∷ vArg (proj (quote "
        ^ field ^ ")) ∷ []) (" ^ body ^ ") ∷ [])\n"
      in
      accepts
        (nested "Inner.value" "term"
        ^ "ok : Inner.value (Outer.inner out) ≡ 4\nok = refl\n");
      rejects (record ^ "  ∷ [])\n") "no clause defines the field inner";
      rejects (nested "Inner.value" "lit (string \"bad\")") "!=<";
      rejects (nested "Outer.first" "term") "is not a field";
      rejects (nested "zero" "term") "not a field")
