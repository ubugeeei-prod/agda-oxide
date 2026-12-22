let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "quotation" @@ fun it ->
  it "should keep imported arguments under a shared module name prefix"
    (fun () ->
      let modules =
        [
          ( "Parent",
            {|{-# OPTIONS --safe #-}
open import Agda.Builtin.Nat using (Nat)
module Parent (n : Nat) where

get : Nat
get = n
|}
          );
        ]
      in
      let source arity rhs =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
open import Agda.Builtin.Nat using (Nat)
module Parent.Child (n : Nat) where
import Parent
open import Agda.Builtin.Reflection using (Term; def; arg; var; TC; unify; bindTC; inferType)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)

count : Term → Nat
count (def (quote Parent.get) (arg _ (var 0 []) ∷ [])) = 1
count (def (quote Parent.get) []) = 0
count _ = 2

arity : count (quoteTerm (Parent.get n)) ≡ %d
arity = refl

macro
  replay : Term → Term → TC ⊤
  replay t h = bindTC (inferType t) λ _ → unify h t

test : replay (Parent.get 3) ≡ %s
test = refl
|}
          arity rhs
      in
      accepts ~bare:true ~modules (source 1 "3");
      rejects ~bare:true ~modules (source 0 "3") "!=<";
      rejects ~bare:true ~modules (source 1 "n") "!=<";
      let missing =
        source 1 "3"
        ^ {|
macro
  missing : Term → TC ⊤
  missing h = unify h (def (quote Parent.get) [])

value : Nat
value = missing
|}
      in
      rejects ~bare:true ~modules missing "!=<");
  it "should keep fixed and caller operands in order across tactic aliases"
    (fun () ->
      let source count =
        let name i = if i = 0 then "relay" else "step" ^ string_of_int i in
        let aliases =
          List.init count (fun i ->
              Printf.sprintf "%s : Nat → Nat → Term → TC ⊤\n%s = %s\n"
                (name (i + 1))
                (name (i + 1))
                (name i))
          |> String.concat ""
        in
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module AliasChain where
open import Agda.Builtin.Nat using (Nat; _*_; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; lit; nat; bindTC; quoteTC; unify)
open import Agda.Builtin.Unit using (⊤)
id : Nat → Nat
id n = n
tag : Term → Nat
tag (def (quote id) _) = 1
tag (lit (nat _)) = 2
tag _ = 3
inspect : Nat → Nat → Nat → Term → TC ⊤
inspect x y z h = bindTC (quoteTC x) λ a →
                  bindTC (quoteTC y) λ b →
                  bindTC (quoteTC z) λ c →
                  unify h (lit (nat (tag a * 100 + tag b * 10 + tag c)))
fixed : Nat → Nat → Term → TC ⊤
fixed = inspect (id 4)
relay : Nat → Nat → Term → TC ⊤
relay = fixed
%smacro
  ask : Nat → Term → TC ⊤
  ask = %s 4
answer : Nat
answer = ask (id 4)
|}
          aliases (name count)
      in
      List.iter
        (fun count ->
          let program = source count in
          accepts ~bare:true (program ^ "ok : answer ≡ 121\nok = refl\n");
          rejects ~bare:true (program ^ "bad : answer ≡ 211\nbad = refl\n") "!=")
        [ 0; 5; 6 ]);
  it "should keep the caller's syntax when a tactic drops a fixed argument"
    (fun () ->
      let source =
        {|{-# OPTIONS --safe #-}
module Dropped where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; lit; nat; bindTC; quoteTC; unify)
open import Agda.Builtin.Unit using (⊤)
id : Nat → Nat
id n = n
tag : Term → Nat
tag (def (quote id) _) = 1
tag (lit (nat _)) = 2
tag _ = 3
inspect : Nat → Nat → Term → TC ⊤
inspect x y h = bindTC (quoteTC y) λ a → unify h (lit (nat (tag a)))
wrapper : Nat → Nat → Nat → Term → TC ⊤
wrapper x y = inspect y
macro
  ask : Nat → Term → TC ⊤
  ask = wrapper 4 (id 4)
|}
      in
      let program arg expected =
        source
        ^ Printf.sprintf
            "answer : Nat\nanswer = ask %s\nok : answer ≡ %d\nok = refl\n" arg
            expected
      in
      accepts ~bare:true (program "(id 4)" 1);
      accepts ~bare:true (program "4" 2);
      rejects ~bare:true (program "(id 4)" 2) "!=");
  it "should quote the type forwarded to a helper through an implicit argument"
    (fun () ->
      let source name =
        {|{-# OPTIONS --safe #-}
module ForwardedType where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection using
  (Term; TC; def; con; unify; quoteTC; bindTC; typeError; strErr)

Alias : Set
Alias = Nat
inspect : Term → Term → TC ⊤
inspect (def (quote Alias) []) h = unify h (con (quote tt) [])
inspect _ _ = typeError (strErr "wrong name" ∷ [])

helper : {T : Set} → T → Term → TC ⊤
helper {T} x h = bindTC (quoteTC T) λ t → inspect t h

macro
  solve : (T : Set) → T → Term → TC ⊤
  solve T x h = helper x h

test : ⊤
test = solve |}
        ^ name ^ " 4\n"
      in
      accepts ~bare:true (source "Alias");
      rejects ~bare:true (source "Nat") "wrong name");
  it "should retain the domain and result syntax of a constant lambda's type"
    (fun () ->
      let source name =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module ConstantType where
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Reflection using
  (Term; TC; def; con; arg; abs; pi; unify; quoteTC; reduce; bindTC; typeError; strErr)

inspect : Term → Term → TC ⊤
inspect (pi (arg _ (def (quote ⊤) [])) (abs _ (def (quote _≡_) (_ ∷ _ ∷ arg _ (def (quote _+_) _) ∷ _ ∷ [])))) h =
  unify h (con (quote tt) [])
inspect _ _ = typeError (strErr "wrong product" ∷ [])

macro
  solve : {A : Set} → A → Term → TC ⊤
  solve {A} _ h = bindTC (quoteTC A) λ t → bindTC (reduce t) λ v → inspect v h

Alias : Set
Alias = ⊤

module _ (assumption : 0 + 48 ≡ 42) where
  test : ⊤
  test = solve (λ (_ : %s) → assumption)
|}
          name
      in
      accepts ~bare:true (source "⊤");
      rejects ~bare:true (source "Alias") "wrong product";
      rejects ~bare:true (source "Nat") "wrong product");
  it "should retain the written product of a direct clause argument" (fun () ->
      let source name =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module ClauseType where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Reflection using
  (Term; TC; def; con; arg; abs; pi; unify; quoteTC; reduce; bindTC; typeError; strErr)

inspect : Term → Term → TC ⊤
inspect (pi (arg _ (def (quote ⊤) [])) (abs _ (def (quote _≡_) _))) h =
  unify h (con (quote tt) [])
inspect _ _ = typeError (strErr "wrong product" ∷ [])

macro
  solve : {A : Set} → A → Term → TC ⊤
  solve {A} _ h = bindTC (quoteTC A) λ t → bindTC (reduce t) λ v → inspect v h

Alias : Set
Alias = ⊤
test : (%s → 48 ≡ 42) → ⊤
test hyp = solve hyp
|}
          name
      in
      accepts ~bare:true (source "⊤");
      rejects ~bare:true (source "Alias") "wrong product");
  it "should retain both operands of a partially applied macro alias" (fun () ->
      let source =
        {|
module Alias where
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
id : Nat → Nat
id n = n
tag : Term → Nat
tag (def (quote id) _) = 1
tag (lit (nat _)) = 2
tag _ = 3
inspect : Nat → Nat → Term → TC ⊤
inspect x y h = bindTC (quoteTC x) λ a →
                bindTC (quoteTC y) λ b →
                unify h (lit (nat (tag a * 10 + tag b)))
macro
  ask : Nat → Term → TC ⊤
  ask = inspect (id 4)
  nested : Nat → Term → TC ⊤
  nested x h = inspect (id x) x h
answer : Nat
answer = ask 4
forwarded : Nat
forwarded = nested 4
checked : forwarded ≡ 12
checked = refl
|}
      in
      accepts ~bare:true (source ^ "ok : answer ≡ 12\nok = refl\n");
      rejects ~bare:true (source ^ "wrong : answer ≡ 22\nwrong = refl\n") "!=");
  it "should reflect the inferred levels of a partial application" (fun () ->
      accepts ~bare:true
        {|
module Test where
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection using (Term)
open import Agda.Primitive using (Level; lzero)
open import Agda.Builtin.Equality
private
  variable
    a b : Level
    A : Set a
    B : Set b
map : (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs
t : Term
t = quoteTerm (map suc)
same : t ≡ quoteTerm (map {lzero} {Nat} {lzero} {Nat} suc)
same = refl
|});
  it
    "should preserve pattern lambda row order, telescopes and de Bruijn indices"
    (fun () ->
      let source name variable body absurd =
        Printf.sprintf
          {|
{-# OPTIONS --safe #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using
  (Arg; arg; arg-info; visible; modality; relevant; quantity-ω;
   Term; Pattern; con; def; var; pat-lam; clause; absurd-clause; absurd; pi; abs)
data Empty : Set where
v : {A : Set} → A → Arg A
v = arg (arg-info visible (modality relevant quantity-ω))

keep : (A : Set) → A → A
keep A x = x

p : quoteTerm (keep (Nat → Nat) (λ { (suc k) → k ; zero → zero })) ≡
    def (quote keep)
      (v (pi (v (def (quote Nat) [])) (abs "_" (def (quote Nat) []))) ∷
       v (pat-lam
         (clause (("%s" , v (def (quote Nat) [])) ∷ [])
           (v (con (quote suc) (v (var %d) ∷ [])) ∷ []) (var %d []) ∷
          clause [] (v (con (quote zero) []) ∷ []) (con (quote zero) []) ∷ [])
         []) ∷ [])
p = refl

q : quoteTerm (keep (Empty → Nat) (λ ())) ≡
    def (quote keep)
      (v (pi (v (def (quote Empty) [])) (abs "_" (def (quote Nat) []))) ∷
       v (pat-lam
         (absurd-clause (("()" , v (def (quote Empty) [])) ∷ [])
           (v (absurd %d) ∷ []) ∷ []) []) ∷ [])
q = refl
|}
          name variable body absurd
      in
      accepts ~bare:true (source "k" 0 0 0);
      rejects ~bare:true (source "n" 0 0 0) "!=<";
      rejects ~bare:true (source "k" 1 0 0) "!=<";
      rejects ~bare:true (source "k" 0 1 0) "!=<";
      rejects ~bare:true (source "k" 0 0 1) "!=<");
  it
    "should report declared, copied and renamed fixities with stable name \
     identity" (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
module A where
  infixr 5 _⊖_
  _⊖_ : Set → Set → Set
  x ⊖ y = y
open A renaming (_⊖_ to infixl 8.5 _⊘_)
p : primQNameFixity (quote _⊘_) ≡ fixity left-assoc (related 8.5)
p = refl
q : primQNameFixity (quote A._⊖_) ≡ fixity right-assoc (related 5.0)
q = refl
module B = A
r : primQNameFixity (quote B._⊖_) ≡ fixity right-assoc (related 5.0)
r = refl
s : primQNameFixity (quote Name) ≡ fixity non-assoc unrelated
s = refl
t : quote A._⊖_ ≡ quote _⊘_
t = refl
infix 20 _⊡_
_⊡_ : Set → Set → Set
A ⊡ B = A
u : primQNameFixity (quote _⊡_) ≡ fixity non-assoc (related 20.0)
u = refl
|});
  it "should retain the first quoted fixity across repeated openings" (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
module A where
  infixr 5 _⊖_
  _⊖_ : Set → Set → Set
  x ⊖ y = y
open A renaming (_⊖_ to infixl 8.5 _⊘_)
open A renaming (_⊖_ to infixr 6 _⊘_)
p : primQNameFixity (quote _⊘_) ≡ fixity left-assoc (related 8.5)
p = refl
|});
  it "should distinguish undeclared precedence from an explicit level twenty"
    (fun () ->
      rejects ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
p : primQNameFixity (quote Name) ≡ fixity non-assoc (related 20.0)
p = refl
|}
        "!=");
  it "should reflect terms as pinned Agda does" (fun () ->
      (* Each equation was checked with Agda 2.8.0. *)
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Maybe
open import Agda.Builtin.Sigma
open import Agda.Builtin.String
open import Agda.Builtin.Reflection
open import Agda.Primitive

info : Visibility → ArgInfo
info v = arg-info v (modality relevant quantity-ω)
vArg hArg : {A : Set} → A → Arg A
vArg = arg (info visible)
hArg = arg (info hidden)

id : {A : Set} → A → A
id x = x

p1 : quoteTerm (λ {A : Set} (x : A) → x) ≡ lam hidden (abs "A" (lam visible (abs "x" (var 0 []))))
p1 = refl
p2 : quoteTerm (just 1) ≡ con (quote just) (hArg unknown ∷ hArg unknown ∷ vArg (lit (nat 1)) ∷ [])
p2 = refl
p3 : quoteTerm (Nat → Nat) ≡ pi (vArg (def (quote Nat) [])) (abs "_" (def (quote Nat) []))
p3 = refl
p4 : quoteTerm Set ≡ agda-sort (lit 0)
p4 = refl
p5 : quoteTerm (λ (p : Σ Nat (λ _ → Nat)) → fst p) ≡ lam visible (abs "p" (def (quote fst) (hArg unknown ∷ hArg unknown ∷ hArg unknown ∷ hArg unknown ∷ vArg (var 0 []) ∷ [])))
p5 = refl
p6 : quoteTerm (λ (x : Nat) → suc x) ≡ con (quote suc) []
p6 = refl
p7 : quoteTerm (id 1) ≡ def (quote id) (hArg (def (quote Nat) []) ∷ vArg (lit (nat 1)) ∷ [])
p7 = refl
p8 : quoteTerm "a" ≡ lit (string "a")
p8 = refl
p9 : (n : Nat) → quoteTerm n ≡ var 0 []
p9 n = refl
p10 : quoteTerm (quote Nat) ≡ lit (name (quote Nat))
p10 = refl
p11 : quoteTerm ((x : Nat) → x ≡ x) ≡ pi (vArg (def (quote Nat) [])) (abs "x" (def (quote _≡_) (hArg (def (quote lzero) []) ∷ hArg (def (quote Nat) []) ∷ vArg (var 0 []) ∷ vArg (var 0 []) ∷ [])))
p11 = refl
|});
  it "should leave out the parameters of the enclosing module" (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection

vArg hArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))
hArg = arg (arg-info hidden (modality relevant quantity-ω))

module M (A : Set) where
  f : A → A
  f x = x
  data D : Set where
    c : A → D
  record R : Set where
    field fld : A
  open R
  t : quoteTerm f ≡ def (quote f) []
  t = refl
  t2 : (a : A) → quoteTerm (c a) ≡ con (quote c) (vArg (var 0 []) ∷ [])
  t2 a = refl
  t3 : (r : R) → quoteTerm (fld r) ≡ def (quote fld) (vArg (var 0 []) ∷ [])
  t3 r = refl

module N (B : Set) where
  u : quoteTerm (M.f B) ≡ def (quote M.f) (vArg (var 0 []) ∷ [])
  u = refl
  u2 : (b : B) → quoteTerm (M.c {B} b) ≡ con (quote M.c) (hArg unknown ∷ vArg (var 0 []) ∷ [])
  u2 b = refl
|});

  Quotation_kit_test.register it;
  Quotation_context_test.register_contraction it;
  Quotation_kit_test.register_erasure it;
  Quotation_context_test.register it;
  let inspect computation shape =
    Printf.sprintf
      {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
inspect : Term → Term → TC ⊤
inspect (%s) h = unify h (lit (nat 7))
inspect _ _ = typeError (strErr "wrong index" ∷ [])
f : ℕ → ℕ → ℕ
f a b = unquote λ h → bindTC (%s) λ t → inspect t h
ok : f 2 5 ≡ 7
ok = refl
|}
      shape computation
  in
  it "should discard unused tactic captures before rebasing a local let"
    (fun () ->
      let operand = "quoteTC (let x = a in x)" in
      accepts (inspect operand "var 1 []");
      rejects (inspect operand "var 0 []") "wrong index";
      accepts
        (inspect "quoteTC (let x = suc b in x)"
           "con (quote suc) (arg _ (var 0 []) ∷ [])"));
  it "should keep the quoteTC hole out of the reflected context" (fun () ->
      accepts (inspect "quoteTC b" "var 0 []");
      accepts
        (inspect "quoteTC (λ (x : ℕ) → x)" "lam visible (abs _ (var 0 []))");
      rejects (inspect "quoteTC b" "var 1 []") "wrong index");
  let addition left right =
    Printf.sprintf
      "lam visible (abs _ (lam visible (abs _ (def (quote _+_) (arg _ (var %d \
       []) ∷ arg _ (var %d []) ∷ [])))))"
      left right
  in
  it "should shift only the free variables under quoted lambdas" (fun () ->
      (* The reflected context is y, x, b, a in de Bruijn order. *)
      let check body local outer =
        inspect ("quoteTC (λ (x y : ℕ) → " ^ body ^ ")") (addition local outer)
      in
      accepts (check "x + a" 1 3);
      accepts (check "y + b" 0 2);
      rejects (check "x + a" 0 3) "wrong index";
      rejects (check "x + a" 1 2) "wrong index");
  it "should contract an eta expansion inside a quoted operand" (fun () ->
      let contracted =
        "lam visible (abs _ (def (quote _+_) (arg _ (var 2 []) ∷ [])))"
      in
      List.iter
        (fun computation ->
          accepts (inspect computation contracted);
          rejects (inspect computation (addition 3 0)) "wrong index")
        [
          "quoteTC (λ (x z : ℕ) → a + z)";
          "bindTC (returnTC (λ (z : ℕ) → a + z)) λ k → quoteTC (λ (x : ℕ) → k)";
        ]);
  it "should preserve a returned lambda's own binder under a new lambda"
    (fun () ->
      (* Substituting k under x puts z at index zero and shifts a past
         both lambdas and the other argument b. *)
      let captured argument =
        Printf.sprintf
          "bindTC (returnTC (λ (z : ℕ) → z + %s)) λ k → quoteTC (λ (x : ℕ) → k)"
          argument
      in
      accepts (inspect (captured "a") (addition 0 3));
      accepts (inspect (captured "b") (addition 0 2));
      rejects (inspect (captured "a") (addition 1 3)) "wrong index";
      rejects (inspect (captured "a") (addition 0 2)) "wrong index");
  it "should quote what unquote builds in the form it was written" (fun () ->
      (* Agda 2.8.0 accepts the first file and rejects the second: unquote
         builds [suc (suc zero)] from constructors, not the literal. *)
      let header =
        "open import Agda.Builtin.Reflection\n\
         open import Agda.Builtin.Unit\n\
         give : Term → Term → TC ⊤\n\
         give t hole = unify hole t\n\
         take : Term → Term → TC ⊤\n\
         take t hole = unify t hole\n"
      in
      accepts
        (header
       ^ "two : Term\n\
          two = quoteTerm (suc (suc zero))\n\
          a : quoteTerm (unquote (give two)) ≡ two\n\
          a = refl\n\
          b : quoteTerm (unquote (take two)) ≡ two\n\
          b = refl\n\
          c : quoteTerm (unquote (λ h → catchTC (bindTC (unify h two) λ _ → \
          typeError []) (unify h (lit (nat 2))))) ≡ lit (nat 2)\n\
          c = refl\n");
      rejects
        (header
       ^ "back : quoteTerm (unquote (give (quoteTerm (suc (suc zero))))) ≡ lit \
          (nat 2)\n\
          back = refl\n")
        "!=<";
      (* Agda 2.8.0 reflects the hidden argument as [suc zero], which the
         value [1] that agx solved it with cannot tell. *)
      rejects
        (header
       ^ "idN : {n : ℕ} → n ≡ n → ℕ\n\
          idN _ = 0\n\
          t : Term\n\
          t = quoteTerm (idN (refl {x = suc zero}))\n")
        "unsupported: quoteTerm of a solved metavariable whose solution holds \
         a natural number");
  it "should refuse what it cannot reflect" (fun () ->
      let reflection = "open import Agda.Builtin.Reflection\n" in
      rejects
        (reflection ^ "t : Term\nt = quoteTerm _\n")
        "unsupported: quoteTerm of a term with unsolved metavariables";
      rejects "x : ℕ\nx = quoteTerm zero\n" "builtin (Agda.Builtin.Reflection)";
      (* The result is a term, not a function. *)
      rejects (reflection ^ "t : Term\nt = quoteTerm zero zero\n") "")
