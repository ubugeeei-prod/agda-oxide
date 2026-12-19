let accepts, rejects = Source_cases.(accepts, rejects)

let header, run, generating, clause1, define, declared, identity =
  Metaprograms_sources_test.
    (header, run, generating, clause1, define, declared, identity)

let register it =
  it "should inspect matching instances of a fresh closed goal" (fun () ->
      let source ?(keep = "false") ?(extra = "") index pattern =
        {|
module test where
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Sigma using (_,_)
record C (i : Nat) : Set where
  constructor wrap
  field n : Nat
instance
  witness : C 0
  witness = wrap 3
|}
        ^ extra
        ^ {|
query : Term → TC (Agda.Builtin.Sigma.Σ Nat λ _ → Agda.Builtin.Bool.Bool)
query (meta m []) = bindTC (getInstances m) λ where
  |}
        ^ pattern ^ {| → returnTC (1 , |} ^ keep
        ^ {|)
  _ → typeError (strErr "wrong candidates" ∷ [])
query _ = typeError (strErr "wrong hole" ∷ [])
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (runSpeculative (bindTC (checkType unknown (quoteTerm (C |}
        ^ index
        ^ {|))) query)) λ n → unify h (lit (nat n))
test : Nat
test = inspect
|}
      in
      let witness = "(def (quote witness) [] ∷ [])" in
      let extra = "  next : {i : Nat} → C (suc i)\n  next {i} = wrap i\n" in
      accepts ~bare:true (source ~extra "1" "(def (quote next) [] ∷ [])");
      accepts ~bare:true (source ~extra "0" witness);
      rejects ~bare:true (source ~extra "1" witness) "wrong candidates";
      accepts ~bare:true (source "0" witness);
      accepts ~bare:true (source "1" "[]");
      rejects ~bare:true
        (source ~keep:"true" "0" witness)
        "runSpeculative with pending obligations";
      rejects ~bare:true (source "1" witness) "wrong candidates");
  it "should format a visible constructor or definition as a reflected string"
    (fun () ->
      let source term expected =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Sigma
open import Agda.Builtin.String
open import Agda.Builtin.List
open import Agda.Builtin.Equality
example : String
example = ""
macro
  render : Term → TC ⊤
  render h = bindTC (formatErrorParts (termErr (%s) ∷ []))
    λ s → unify h (lit (string s))
test : render ≡ "%s"
test = refl
|}
          term expected
      in
      accepts ~bare:true (source "con (quote _,_) []" "_,_");
      accepts ~bare:true (source "def (quote example) []" "example");
      rejects ~bare:true (source "def (quote example) []" "other") "!=";
      rejects ~bare:true
        (source
           "def (quote example) (arg (arg-info visible (modality relevant \
            quantity-ω)) unknown ∷ [])"
           "example")
        "formatErrorParts outside a visible head");
  it "should keep a written datatype index intact during weak head reduction"
    (fun () ->
      let source index =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType; reduce; arg)

id : Nat → Nat
id n = n
data Tag : Nat → Set where
  tagged : ∀ n → Tag n
inspect : Term → Term → TC ⊤
inspect (def (quote Tag) (arg ai (def (quote id) _) ∷ [])) h =
  unify h (con (quote tagged) (arg ai (con (quote zero) []) ∷ []))
inspect _ h = typeError (strErr "wrong argument" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → bindTC (reduce ty) (λ v → inspect v h))
test : Tag %s
test = probe
|}
          index
      in
      accepts ~bare:true (source "(id zero)");
      rejects ~bare:true (source "zero") "wrong argument");
  it "should expose the datatype head and normalise its index on request"
    (fun () ->
      let source head =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection using
  (Term; TC; def; con; arg; unify; inferType; bindTC; reduce; normalise)

data Tag : Nat → Set where
  mk : (n : Nat) → Tag n

Alias : Nat → Set
Alias n = Tag n

inspect : Term → Term → TC ⊤
inspect (def (quote %s) (arg ai n ∷ [])) h =
  bindTC (normalise n) (λ m → unify h (con (quote mk) (arg ai m ∷ [])))
inspect _ h = unify h (quoteTerm (mk zero))

macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → bindTC (reduce ty) (λ v → inspect v h))

p : Alias (suc zero)
p = probe
|}
          head
      in
      accepts ~bare:true (source "Tag");
      rejects ~bare:true (source "Alias") "!=<");
  it "should resolve a sibling instance before and after its generated clauses"
    (fun () ->
      let program visibility first second =
        generating
        ^ Printf.sprintf
            {|
iArg : {A : Set} → A → Arg A
iArg = arg (arg-info %s (modality relevant quantity-ω))
choose : {{n : ℕ}} → ℕ
choose {{n}} = n

unquoteDecl generated selected = bindTC (quoteTC ℕ) λ t →
  bindTC (declareDef (iArg generated) t) λ _ →
  bindTC (declareDef (vArg selected) t) λ _ →
  bindTC (%s) λ _ →
  %s

ok : selected ≡ 7
ok = refl
|}
            visibility first second
      in
      let seven = "defineFun generated (clause [] [] (lit (nat 7)) ∷ [])" in
      let choose name =
        "defineFun " ^ name ^ " (clause [] [] (def (quote choose) []) ∷ [])"
      in
      let selected = choose "selected" in
      accepts (program "instance′" seven selected);
      accepts (program "instance′" selected seven);
      rejects (program "visible" seven selected) "No instance of type";
      rejects
        (program "instance′"
           "defineFun selected (clause [] [] (lit (nat 7)) ∷ [])"
           (choose "generated"))
        "termination checking failed");
  it "should resolve a reflected instance only when declared as one" (fun () ->
      let generated visibility declaration result =
        generating ^ "\niArg : {A : Set} → A → Arg A\niArg = arg (arg-info "
        ^ visibility ^ " (modality relevant quantity-ω))\n"
        ^ "unquoteDecl generated = bindTC (quoteTC ℕ) λ t →\n  " ^ declaration
        ^ {|
choose : {{n : ℕ}} → ℕ
choose {{n}} = n

ok : choose ≡ |} ^ result
        ^ "\nok = refl\n"
      in
      let function_ =
        {|bindTC (declareDef (iArg generated) t) λ _ →
  defineFun generated (clause [] [] (lit (nat 7)) ∷ [])|}
      in
      let axiom = "declarePostulate (iArg generated) t" in
      accepts (generated "instance′" function_ "7");
      rejects
        (generating
       ^ "unquoteDecl x = bindTC (quoteTC ℕ) λ t → declareDef (arg (arg-info \
          instance′ (modality relevant quantity-ω)) x) t\n")
        "Missing definition for x";
      rejects (generated "visible" function_ "7") "No instance of type";
      rejects (generated "instance′" function_ "8") "!=<";
      accepts (generated "instance′" axiom "generated");
      rejects ~options:"{-# OPTIONS --safe #-}\n"
        (generated "instance′" axiom "generated")
        "Cannot postulate generated with safe flag");
  it "should infer the universe of a quoted function from a field" (fun () ->
      let generated result =
        header ^ "\nidentity : ∀ {ℓ} {A : Set ℓ} → A → A\nidentity x = x\n"
        ^ "record Result : Set where\n  field apply : ℕ → " ^ result
        ^ {|
generate : ∀ {ℓ} {A : Set ℓ} → Name → (A → A) → TC ⊤
generate n f = bindTC (quoteTC f) λ t → defineFun n
  (clause [] (vArg (proj (quote Result.apply)) ∷ []) t ∷ [])
out : Result
unquoteDef out = generate out identity
|}
      in
      accepts (generated "ℕ" ^ "ok : Result.apply out 4 ≡ 4\nok = refl\n");
      rejects (generated "⊤") "!=<");
  it "should infer a generated signature from its local use" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let generated body =
        header
        ^ {|
identity : {A : Set} → A → A
identity x = x
record Result (A : Set) : Set where
  field apply : A → A
generate : {A : Set} → Name → (A → A) → TC ⊤
generate {A} n f = bindTC (quoteTC (Result A)) λ ty →
  bindTC (declareDef (vArg n) ty) λ _ →
  bindTC (quoteTC f) λ t → defineFun n
  (clause [] (vArg (proj (quote Result.apply)) ∷ []) |}
        ^ body
        ^ {| ∷ [])
test : Result ℕ
test = out
  where
  unquoteDecl out = generate out identity
ok : Result.apply test 4 ≡ 4
ok = refl
|}
      in
      accepts ~options (generated "t");
      rejects ~options (generated "(lit (nat 0))") "!=<");
  it "should check generated definitions as pinned Agda does" (fun () ->
      (* Agda 2.8.0 accepts each of these. *)
      accepts
        (generating
       ^ "plus : ℕ → ℕ → ℕ\n\
          unquoteDef plus = defineFun plus\n\
         \  ( clause ((\"n\" , vArg natT) ∷ []) (vArg (con (quote zero) []) ∷ \
          vArg (var 0) ∷ []) (var 0 [])\n\
         \  ∷ clause ((\"m\" , vArg natT) ∷ (\"n\" , vArg natT) ∷ []) (vArg \
          (con (quote suc) (vArg (var 1) ∷ [])) ∷ vArg (var 0) ∷ []) (con \
          (quote suc) (vArg (def plus (vArg (var 1 []) ∷ vArg (var 0 []) ∷ \
          [])) ∷ []))\n\
         \  ∷ [])\n\
          ok : plus 2 3 ≡ 5\n\
          ok = refl\n\
          unquoteDecl double = bindTC (freshName \"helper\") λ helper → bindTC \
          (quoteTC (ℕ → ℕ)) λ t → bindTC (declareDef (vArg helper) t) λ _ → \
          bindTC (defineFun helper (clause ((\"n\" , vArg natT) ∷ []) (vArg \
          (var 0) ∷ []) (def (quote plus) (vArg (var 0 []) ∷ vArg (var 0 []) ∷ \
          [])) ∷ [])) λ _ → bindTC (declareDef (vArg double) t) λ _ → \
          defineFun double (clause ((\"n\" , vArg natT) ∷ []) (vArg (var 0) ∷ \
          []) (def helper (vArg (var 0 []) ∷ [])) ∷ [])\n\
          ok′ : double 3 ≡ 6\n\
          ok′ = refl\n"
        ^ define "isTwo"
            "(clause [] (vArg (lit (nat 2)) ∷ []) (lit (nat 1)) ∷ clause \
             ((\"n\" , vArg natT) ∷ []) (vArg (var 0) ∷ []) (lit (nat 0)) ∷ \
             [])"
        ^ "two : isTwo 2 ≡ 1\n\
           two = refl\n\
           elim : {A : Set} → ⊥ → A\n\
           unquoteDef elim = defineFun elim (absurd-clause ((\"A\" , hArg \
           (agda-sort (lit 0))) ∷ (\"b\" , vArg (def (quote ⊥) [])) ∷ []) \
           (hArg (var 1) ∷ vArg (absurd 0) ∷ []) ∷ [])\n\
           sym : {x y : ℕ} → x ≡ y → y ≡ x\n\
           unquoteDef sym = defineFun sym (clause ((\"x\" , hArg natT) ∷ []) \
           (hArg (var 0) ∷ hArg (dot (var 0 [])) ∷ vArg (con (quote refl) []) \
           ∷ []) (con (quote refl) []) ∷ [])\n\
           text : String → ℕ → ℕ\n\
           unquoteDef text = defineFun text (clause ((\"_\" , vArg natT) ∷ []) \
           (vArg (lit (string \"a\")) ∷ vArg (var 0) ∷ []) (lit (nat 1)) ∷ \
           clause ((\"_\" , vArg (def (quote String) [])) ∷ (\"_\" , vArg \
           natT) ∷ []) (vArg (var 1) ∷ vArg (var 0) ∷ []) (var 0 []) ∷ [])\n\
           a : text \"a\" 5 ≡ 1\n\
           a = refl\n\
           b : text \"b\" 5 ≡ 5\n\
           b = refl\n\
           module M (k : ℕ) where\n\
          \  addK : ℕ → ℕ\n\
          \  unquoteDef addK = defineFun addK (clause ((\"x\" , vArg natT) ∷ \
           []) (vArg (var 0) ∷ []) (def (quote plus) (vArg (var 0 []) ∷ vArg \
           (var 1 []) ∷ [])) ∷ [])\n\
          \  const : ℕ → ℕ → ℕ\n\
          \  unquoteDef const = defineFun const (clause ((\"x\" , vArg natT) ∷ \
           []) (vArg (var 0) ∷ []) (lam visible (abs \"y\" (var 1 []))) ∷ [])\n\
           k : M.addK 10 1 ≡ 11\n\
           k = refl\n\
           c : M.const 0 7 8 ≡ 7\n\
           c = refl\n"));
  it "should reject generated definitions that pinned Agda rejects" (fun () ->
      (* Agda 2.8.0 rejects each of these, for the same reason. *)
      rejects
        (generating
        ^ define "pred"
            (clause1 "[]" "vArg (con (quote zero) []) ∷ []" "lit (nat 0)"))
        "incomplete pattern matching";
      rejects
        (generating
        ^ define "loop"
            (clause1 "(\"n\" , vArg natT) ∷ []" "vArg (var 0) ∷ []"
               "def loop (vArg (var 0 []) ∷ [])"))
        "termination checking failed";
      rejects
        (generating
        ^ define "bad"
            (clause1 "(\"n\" , vArg natT) ∷ []" "vArg (var 0) ∷ []"
               "lit (string \"no\")"))
        "!=<";
      rejects
        (generating
        ^ define "one"
            (clause1 "(\"n\" , vArg natT) ∷ []" "vArg (var 0) ∷ []"
               "lit (nat 1)")
        ^ "no : one 0 ≡ 0\nno = refl\n")
        "!=<";
      rejects
        (generating
       ^ "unquoteDecl x = bindTC (quoteTC ℕ) λ t → declareDef (vArg x) t\n")
        "Missing definition for x";
      rejects (generating ^ "unquoteDecl x = returnTC tt\n") "Unbound name: x";
      rejects
        (generating
       ^ "unquoteDecl x = bindTC (quoteTC ℕ) λ t → bindTC (declareDef (hArg x) \
          t) λ _ → returnTC tt\n")
        "Cannot declare hidden function x";
      rejects
        (generating
        ^ define "k"
            (clause1 "(\"m\" , vArg natT) ∷ (\"n\" , vArg natT) ∷ []"
               "vArg (var 0) ∷ []" "var 0 []"))
        "Missing bindings for telescope variable m.";
      rejects
        (generating
       ^ "unquoteDecl x = bindTC (declareDef (vArg x) (lit (nat 3))) λ _ → \
          returnTC tt\n")
        "!=<";
      rejects
        (generating
       ^ "second : ℕ → ℕ → ℕ\n\
          unquoteDef second = defineFun second (clause ((\"m\" , vArg natT) ∷ \
          (\"n\" , vArg natT) ∷ []) (vArg (var 1) ∷ vArg (var 0) ∷ []) (var 1 \
          []) ∷ [])\n\
          no : second 1 2 ≡ 2\n\
          no = refl\n")
        "!=<";
      rejects
        (generating ^ "unquoteDecl x = defineFun x " ^ identity ^ "\n")
        "Missing declaration for x";
      rejects
        (generating ^ declared "x" ^ "defineFun x []\n")
        "Missing definition for x";
      rejects
        (generating
       ^ "unquoteDecl x = bindTC (quoteTC ℕ) λ t → declareDef (vArg (quote \
          natT)) t\n")
        "Multiple definitions of natT.";
      rejects
        (generating
       ^ "phantom : ℕ\nphantom = 0\nunquoteDef phantom = returnTC tt\n")
        "Missing type signatures for unquoteDef phantom";
      rejects ~options:"{-# OPTIONS --safe #-}\n"
        (generating
       ^ "unquoteDecl x = bindTC (quoteTC ℕ) λ t → declarePostulate (vArg x) t\n"
        )
        "Cannot postulate x with safe flag";
      rejects
        (generating
       ^ "unquoteDecl x = bindTC (quoteTC ℕ) λ t → typeError (strErr \"no\" ∷ \
          [])\n")
        "no");
  it "should generate postulates, literal patterns, and lambdas" (fun () ->
      (* Agda 2.8.0 accepts the first module and rejects the others: two
         unbound telescope variables, [con] of a datatype (an internal error
         in Agda), and a non-canonical pattern, clause, argument,
         telescope, and literal. *)
      accepts
        (generating
       ^ "open import Agda.Builtin.Char\n\
          unquoteDecl ax = bindTC (quoteTC ℕ) λ t → declarePostulate (vArg ax) t\n\
          use : ℕ\n\
          use = ax\n\
          k : ℕ → ℕ → ℕ\n\
          unquoteDef k = defineFun k (clause ((\"x\" , vArg natT) ∷ []) (vArg \
          (var 0) ∷ []) (lam visible (abs \"y\" (var 0 []))) ∷ [])\n\
          ok : k 1 2 ≡ 2\n\
          ok = refl\n\
          c : Char → Name → ℕ\n\
          unquoteDef c = defineFun c (clause [] (vArg (lit (char 'a')) ∷ vArg \
          (lit (name (quote zero))) ∷ []) (lit (nat 1)) ∷ clause ((\"\" , vArg \
          natT) ∷ (\"\" , vArg natT) ∷ []) (vArg (var 1) ∷ vArg (var 0) ∷ []) \
          (lit (nat 0)) ∷ [])\n\
          a : c 'a' (quote zero) ≡ 1\n\
          a = refl\n\
          b : c 'a' (quote suc) ≡ 0\n\
          b = refl\n");
      rejects
        (generating
        ^ define "k"
            (clause1
               "(\"a\" , vArg natT) ∷ (\"b\" , vArg natT) ∷ (\"n\" , vArg \
                natT) ∷ []"
               "vArg (var 0) ∷ []" "var 0 []"))
        "Missing bindings for telescope variables a, b.";
      rejects
        (generating
        ^ define "k" (clause1 "[]" "vArg (con (quote ℕ) []) ∷ []" "lit (nat 0)")
        )
        "con applied to a name that is no constructor";
      List.iter
        (fun (postulated, clauses, what) ->
          rejects
            (generating ^ "postulate p : " ^ postulated ^ "\n"
           ^ define "k" clauses)
            ("Cannot unquote non-canonical " ^ what))
        [
          ("Pattern", clause1 "[]" "vArg p ∷ []" "lit (nat 0)", "pattern");
          ("Clause", "(p ∷ [])", "clause");
          ("Arg Pattern", clause1 "[]" "p ∷ []" "lit (nat 0)", "argument");
          ( "Σ String (λ _ → Arg Term)",
            clause1 "p ∷ []" "vArg (var 0) ∷ []" "lit (nat 0)",
            "telescope" );
          ("Literal", clause1 "[]" "vArg (lit p) ∷ []" "lit (nat 0)", "literal");
        ]);
  it "should reserve a fresh name without requiring an unused declaration"
    (fun () ->
      accepts (run "bindTC (freshName \"f\") λ _ → unify h (lit (nat 0))"));
  it "should check private auxiliaries in each tactic invocation" (fun () ->
      let helper body finish =
        header
        ^ {|
macro
  make : Term → TC ⊤
  make hole =
    bindTC (checkType unknown unknown) λ value →
    bindTC (freshName "aux") λ name →
    bindTC (declareDef (vArg name) (def (quote ℕ) [])) λ _ →
|}
        ^ body ^ {|
    bindTC (unify hole (def name [])) λ _ →
    |} ^ finish
        ^ "\n"
      in
      let define value =
        "    bindTC (defineFun name (clause [] [] " ^ value ^ " ∷ [])) λ _ →"
      in
      let solve = "unify value (lit (nat 3))" in
      let use = "result : ℕ\nresult = make\n" in
      let source = helper (define "value") solve ^ use in
      accepts (source ^ "two : ℕ\ntwo = make\nok : result ≡ two\nok = refl\n");
      accepts
        (helper (define "value") "unify value (var 0 [])"
        ^ "f : ℕ → ℕ\nf n = make\nok : f 3 ≡ 3\nok = refl\n");
      rejects (source ^ "bad : result ≡ 2\nbad = refl\n") "!=<";
      rejects (source ^ "bad : ℕ\nbad = aux\n") "not in scope";
      rejects (helper "" solve ^ use) "Missing definition for aux";
      rejects
        (helper (define "value") "returnTC tt" ^ use)
        "unsolved metavariable";
      rejects
        (helper (define "(def name [])") solve ^ use)
        "termination checking failed");
  it "should retry level bounds from nested catchTC and roll back conflicts"
    (fun () ->
      let source first second result =
        header
        ^ {|
open import Agda.Primitive using (Level; _⊔_; lsuc; lzero)
first : Term → Term → TC ⊤
first x y = catchTC (unify (def (quote _⊔_) (vArg x ∷ vArg y ∷ [])) x) (typeError [])
macro
  solve : Term → TC ⊤
  solve h =
    catchTC
      (bindTC (checkType unknown (def (quote Level) [])) λ x →
       bindTC (checkType unknown (def (quote Level) [])) λ y →
       bindTC (first x y) λ _ →
       bindTC (unify x |}
        ^ first ^ {|) λ _ →
       bindTC (unify y |} ^ second
        ^ {|) λ _ →
       unify h (lit (nat 1)))
      (unify h (lit (nat 2)))
test : solve ≡ |}
        ^ result ^ "\ntest = refl\n"
      in
      let zero = "(def (quote lzero) [])" in
      let one = "(def (quote lsuc) (vArg " ^ zero ^ " ∷ []))" in
      accepts (source zero zero "1");
      accepts (source zero one "2");
      rejects (source zero one "1") "!=<";
      rejects (source one "unknown" "1") "unsolved");
  it "should roll back a constant candidate for a variable family" (fun () ->
      accepts
        (header
       ^ {|
data Shape : (Set → Set) → Set₁ where
  constant : {B : Set} → Shape (λ _ → B)
  varying : Shape (λ X → X)
macro
  choose : Term → TC ⊤
  choose hole =
    catchTC
      (bindTC (checkType unknown unknown) λ temporary →
       bindTC (unify temporary (lit (nat 4))) λ _ →
       unify (con (quote constant) []) hole)
      (unify hole (con (quote varying) []))
value : Shape (λ X → X)
value = choose
ok : value ≡ varying
ok = refl
|}
        ));
  it "should discard temporary holes and solutions before the handler"
    (fun () ->
      accepts
        (run
           {|catchTC
  (bindTC (checkType unknown unknown) λ temporary →
   bindTC (unify temporary (lit (nat 1))) λ _ →
   bindTC (unify h temporary) λ _ → typeError [])
  (bindTC (checkType unknown unknown) λ replacement →
   bindTC (unify replacement (lit (nat 2))) λ _ →
   unify h replacement)|}
        ^ "ok : x ≡ 2\nok = refl\n"));
  it "should let getType distinguish reserved names from declared names"
    (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))
known : Name → TC Bool
known n = catchTC (bindTC (getType n) λ _ → returnTC true) (returnTC false)
setup : Name → TC ⊤
setup n = bindTC (known n) λ where
  true → typeError []
  false → bindTC (declareDef (vArg n) (quoteTerm Nat)) λ _ →
    bindTC (known n) λ where
      true → defineFun n (clause [] [] (lit (nat 1)) ∷ [])
      false → typeError []
unquoteDecl answer = setup answer
ok : answer ≡ 1
ok = refl
|};
      rejects
        (generating ^ "unquoteDecl x = bindTC (getType x) λ _ → returnTC tt\n")
        "Unbound name: x";
      rejects
        (generating
       ^ "unquoteDecl x = catchTC (bindTC (getType x) λ _ → returnTC tt) \
          (returnTC tt)\n")
        "Unbound name: x");
  it "should refuse generation that agx does not support" (fun () ->
      List.iter
        (fun (body, reason) ->
          rejects (generating ^ body) ("unsupported: " ^ reason))
        [
          ( "unquoteDecl x = catchTC (bindTC (quoteTC (ℕ → ℕ)) λ t → \
             declareDef (vArg x) t) (returnTC tt)\n",
            "declareDef inside catchTC" );
          ( "f : ℕ → ℕ\nunquoteDecl x = defineFun (quote f) " ^ identity ^ "\n",
            "defining a function that the declaration does not" );
          ( define "p" (clause1 "[]" "vArg (var 0) ∷ []" "lit (nat 0)"),
            "a pattern variable outside the clause telescope" );
          ( define "p" (clause1 "[]" "vArg (lit (nat 300)) ∷ []" "lit (nat 0)"),
            "this literal pattern" );
        ]);
  (* A clause's variables come first, then the module parameters, and a
     let-bound name is no variable. Pinned Agda 2.8.0 gives every verdict. *)
  it "should number the module parameters after a clause's variables" (fun () ->
      let clause ?(rhs = "") index result =
        header
        ^ "open import Agda.Builtin.Equality\n\
           module M (n : ℕ) (k : ℕ) where\n\
          \  f : ℕ → ℕ\n\
          \  f m = " ^ rhs ^ "unquote (λ h → unify h (var "
        ^ string_of_int index ^ " []))\nok : M.f 5 7 2 ≡ " ^ result
        ^ "\nok = refl\n"
      in
      List.iter
        (fun (index, result) ->
          accepts (clause index result);
          accepts (clause ~rhs:"let q = 9 in " index result))
        [ (0, "2"); (1, "7"); (2, "5") ];
      rejects (clause 3 "0") "a reflected variable is out of scope";
      (* A where block sees the pattern variables of its clause, not the
         constructor value that a split put in their place. *)
      let below index result =
        header
        ^ "open import Agda.Builtin.Equality\n\
           f : ℕ → ℕ → ℕ\n\
           f zero b = 0\n\
           f (suc a) b = g\n\
          \  where\n\
          \    g : ℕ\n\
          \    g = unquote (λ h → unify h (var " ^ string_of_int index
        ^ " []))\nok : f 5 7 ≡ " ^ result ^ "\nok = refl\n"
      in
      accepts (below 0 "7");
      accepts (below 1 "4");
      rejects (below 2 "0") "a reflected variable is out of scope");
  (* quoteTC exposes a checked operand as written when reflection can
     represent it. A beta redex cannot be represented and stays withheld;
     pinned Agda 2.8.0 accepts both modules below. *)
  it "should expose a sort operand of quoteTC and withhold a redex" (fun () ->
      let inspect operand result =
        header
        ^ "open import Agda.Builtin.Equality\n\
           open import Agda.Builtin.List\n\
           open import Agda.Primitive\n\
           is : Term → Term → TC ⊤\n\
           is (agda-sort (lit 1)) h = unify h (lit (nat 3))\n\
           is (def (quote _+_) _) h = unify h (lit (nat 4))\n\
           is _ _ = typeError (strErr \"unexpected\" ∷ [])\n\
           q : unquote (λ h → bindTC (quoteTC (" ^ operand
        ^ ")) λ t → is t h) ≡ " ^ result ^ "\nq = refl\n"
      in
      accepts (inspect "Set (lsuc lzero)" "3");
      rejects
        (inspect "(λ (x : ℕ) → x + 1) 2" "4")
        "unsupported: a metaprogram that inspects a withheld reflection");
  it "should read a withheld term by de Bruijn index where it is unquoted"
    (fun () ->
      let quoted =
        "bindTC (extendContext \"y\" (vArg (def (quote ℕ) [])) (bindTC \
         (unquoteTC {A = ℕ} (var 0 [])) quoteTC))"
      in
      (* Agda 2.8.0 accepts the first and rejects the second. *)
      accepts
        (header
       ^ "open import Agda.Builtin.Equality\nf : ℕ → ℕ\nf = unquote λ h → "
       ^ quoted
       ^ " λ t → unify h (lam visible (abs \"z\" t))\nok : f 3 ≡ 3\nok = refl\n"
        );
      rejects
        (header ^ "x : ℕ\nx = unquote λ h → " ^ quoted ^ " (unify h)\n")
        "a reflected variable is out of scope")
