let accepts, rejects = Source_cases.(accepts, rejects)
let header, run = Metaprograms_sources_test.(header, run)

let register it =
  it "should distinguish unused and captured withheld syntax under a lambda"
    (fun () ->
      let source result body =
        Printf.sprintf
          {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
postulate use : (Nat → %s) → Nat
y : Nat
y = unquote λ h → bindTC (inferType (lit (nat 1))) λ t →
  bindTC (quoteTC (use (λ n → %s))) (unify h)
|}
          result body
      in
      accepts (source "Nat" "suc n" ^ "ok : y ≡ use suc\nok = refl\n");
      rejects (source "Term" "t")
        "unsupported: quoteTC of a value that holds a withheld term");
  it
    "should infer a split field with its written parameters and original \
     application" (fun () ->
      let source lhs index param =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection
data Less (n m : Nat) : Set where
  diff : ∀ k (eq : m ≡ suc k + n) → Less n m

pattern v x = arg (arg-info visible (modality relevant quantity-ω)) x
pattern s x = con (quote suc) (v x ∷ [])
one : Nat
one = 1
inspect : Term → Term → TC ⊤
inspect (def (quote _≡_) (_ ∷ _ ∷ v (%s) ∷ v (def (quote _+_) (v (s (var 1 [])) ∷ v (s (var %d [])) ∷ [])) ∷ [])) h = unify h (lit (nat 0))
inspect _ h = typeError (strErr "unexpected field" ∷ [])
macro
  probe : Term → Term → TC ⊤
  probe t h = bindTC (inferType t) (λ ty → inspect ty h)

proof : ∀ {n} → Less n %s → Nat
proof {zero} _ = 0
proof {suc n} (diff k eq) = probe eq
|}
          lhs index param
      in
      let literal = "lit (nat 1)" in
      accepts ~bare:true (source literal 2 "1");
      accepts ~bare:true (source "def (quote one) []" 2 "one");
      rejects ~bare:true (source literal 1 "1") "unexpected field";
      rejects ~bare:true (source literal 2 "one") "unexpected field");
  it "should reflect a module parameter under local and signature binders"
    (fun () ->
      let source index =
        Printf.sprintf
          {|
open import Agda.Builtin.Reflection using
  (Term; TC; var; getType; bindTC; unify; pi; arg; abs; def)
open import Agda.Builtin.Unit using (⊤)
inspect : Term → Term → TC ⊤
inspect (pi (arg _ (def (quote ℕ) [])) (abs _ (var %d []))) h =
  unify h (quoteTerm zero)
inspect _ h = unify h (quoteTerm (suc zero))

module _ (A : Set) (a : A) where
  value : ℕ → A
  value n = a
  test : ℕ → ℕ
  test n = unquote λ h → bindTC (getType (quote value)) λ t → inspect t h
  check : test 0 ≡ 0
  check = refl
|}
          index
      in
      accepts (source 3);
      rejects (source 2) "!=<");
  it "should expose a solved signature hole to getType" (fun () ->
      let source expected =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using
  (Term; TC; def; arg; unify; getType; bindTC)

values : List _
values = zero ∷ []

inspect : Term → Term → TC ⊤
inspect (def (quote List) (_ ∷ arg _ (def (quote %s) []) ∷ [])) h = unify h (quoteTerm zero)
inspect _ h = unify h (quoteTerm (suc zero))

tested : Nat
tested = unquote λ h → bindTC (getType (quote values)) λ t → inspect t h

ok : tested ≡ zero
ok = refl
|}
          expected
      in
      accepts ~bare:true (source "Nat");
      rejects ~bare:true (source "List") "!=<");
  it
    "should expose the signature head and constructor telescope through getType"
    (fun () ->
      let source head =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([])
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using
  (Term; TC; def; pi; arg; abs; unify; getType; bindTC)

Alias : Set
Alias = Nat

postulate value : Alias

inspect : Term → Term → TC ⊤
inspect (def (quote %s) []) h = unify h (quoteTerm zero)
inspect (pi (arg _ (def (quote Nat) [])) (abs _ (def (quote Nat) []))) h =
  unify h (quoteTerm (suc zero))
inspect _ h = unify h (quoteTerm (suc (suc zero)))

a : Nat
a = unquote λ h → bindTC (getType (quote value)) λ t → inspect t h

b : Nat
b = unquote λ h → bindTC (getType (quote suc)) λ t → inspect t h

ok : a ≡ zero
ok = refl
ok′ : b ≡ suc zero
ok′ = refl
|}
          head
      in
      accepts ~bare:true (source "Alias");
      rejects ~bare:true (source "Nat") "!=<");
  it
    "should reflect the written domain of a module variable without reducing \
     its head" (fun () ->
      let source hidden index =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using
  (Term; TC; def; var; arg; unify; inferType; bindTC)

Family : {A : Set} → A → Set
Family n = Nat

inspect : Term → Term → TC ⊤
inspect (def (quote Family) (%s ∷ arg _ (var %d []) ∷ [])) hole = unify hole (quoteTerm zero)
inspect _ hole = unify hole (quoteTerm (suc zero))

macro
  probe : Term → Term → TC ⊤
  probe t h = bindTC (inferType t) (λ ty → inspect ty h)

module _ (n : Nat) (x : Family n) where
  p : probe x ≡ zero
  p = refl
|}
          hidden index
      in
      accepts ~bare:true (source "_" 1);
      rejects ~bare:true (source "_" 0) "!=<";
      rejects ~bare:true
        (source "arg _ (def (quote Nat) [])" 1)
        "unsupported: a metaprogram that inspects a withheld reflection");
  it "should inspect the unapplied telescope of a reflected definition"
    (fun () ->
      let source =
        {|module test where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.List using ([])
open import Agda.Builtin.Reflection using
  (Term; TC; pi; arg; arg-info; hidden; def; unify; inferType; bindTC)

Alias : Set
Alias = Nat

inspect : Term → Term → TC ⊤
inspect (pi (arg (arg-info hidden _) (def (quote Alias) [])) _) h =
  unify h (quoteTerm zero)
inspect _ h = unify h (quoteTerm (suc zero))

macro
  probe : Term → Term → TC ⊤
  probe t h = bindTC (inferType t) (λ ty → inspect ty h)

postulate
  plain : {n : Alias} → Set
  partial : {A : Set} → A → {n : Alias} → Set
  dependent : (A : Set) → {n : A} → Set
  exposed : (n : Alias) → Set
|}
      in
      accepts ~bare:true
        (source
       ^ {|p : probe plain ≡ zero
p = refl
q : probe (partial zero) ≡ zero
q = refl
r : probe exposed ≡ suc zero
r = refl
|}
        );
      rejects ~bare:true
        (source ^ {|p : probe (partial zero) ≡ suc zero
p = refl
|})
        "!=<";
      rejects ~bare:true
        (source
       ^ {|Other : Set
Other = Alias
postulate
  other : {n : Other} → Set
p : probe other ≡ zero
p = refl
|}
        )
        "!=<";
      rejects ~bare:true
        (source ^ {|p : probe (partial {A = Nat} tt) ≡ zero
p = refl
|})
        "⊤ !=< Nat";
      (* Agda also exposes dependent suffixes. Until their substituted
         syntax is available, preserve the refusal to inspect them. *)
      rejects ~bare:true
        (source ^ {|p : probe (dependent Alias) ≡ zero
p = refl
|})
        "unsupported: a metaprogram that inspects a withheld reflection");
  it "should refuse execution of unimplemented TC operations" (fun () ->
      rejects
        (run "solveInstanceConstraints")
        "unsupported: the TC operation solveInstanceConstraints";
      rejects
        (run "bindTC askReconstructed (λ _ → returnTC tt)")
        "unsupported: the TC operation askReconstructed");
  it "should check catchall clauses in a macro block" (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection using (TC; Term; unify)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
macro
  pick : Nat → Term → TC ⊤
  pick zero h = unify h (quoteTerm zero)
  {-# CATCHALL #-}
  pick n h = unify h (quoteTerm (suc zero))
p : pick zero ≡ zero
p = refl
q : pick (suc (suc zero)) ≡ suc zero
q = refl
|});
  it "should scope excluded proper projections and restore the caller's setting"
    (fun () ->
      let program names =
        header
        ^ {|
open import Agda.Builtin.Sigma using (Σ; _,_)
record Box : Set where
  constructor box
  field value other : ℕ

checkName : Σ Bool (λ _ → List Name) → TC ⊤
checkName (false , n ∷ []) with primQNameEquality n (quote Box.value)
... | true = returnTC tt
... | false = typeError (strErr "wrong field" ∷ [])
checkName _ = typeError []

checkDefault : Σ Bool (λ _ → List Name) → TC ⊤
checkDefault (false , []) = returnTC tt
checkDefault _ = typeError []

inside : TC ⊤
inside = bindTC (bindTC askReduceDefs checkName) λ _ →
  bindTC (withReduceDefs (false , []) (bindTC askReduceDefs checkDefault)) λ _ →
  bindTC askReduceDefs checkName

get : ℕ
get = Box.value (box 7 9)

macro
  supply : Term → TC ⊤
  supply h = bindTC (withReduceDefs (false , |}
        ^ names
        ^ {|)
    (bindTC inside λ _ → bindTC (normalise (def (quote get) [])) (unify h)))
    λ _ → bindTC askReduceDefs checkDefault
answer : supply ≡ 7
answer = refl
|}
      in
      accepts (program "quote Box.value ∷ quote Box.value ∷ []");
      rejects (program "quote Box.other ∷ []") "wrong field";
      rejects
        (program "quote Box.value ∷ quote get ∷ []")
        "restricted definition reduction";
      rejects
        (program "quote Box.value ∷ quote Box.other ∷ []")
        "the order of multiple excluded projections");
  it "should expose a reduced path and check both endpoints with no constraints"
    (fun () ->
      let program proof right =
        {|{-# OPTIONS --safe --cubical #-}
module test where
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (false)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Reflection using
  (Term; TC; noConstraints; catchTC; typeError; strErr; lit; nat; def; arg; unify;
   normalise; inferType; reduce; bindTC; withReduceDefs)
record Box : Set where
  constructor box
  field value : Nat
idPath : {n : Nat} → n ≡ n
idPath {n} i = n

expect : Term → Term → TC ⊤
expect (lit (nat 7)) h = noConstraints (catchTC
  (unify h (def (quote |}
        ^ proof
        ^ {|) [])) (typeError (strErr "wrong proof" ∷ [])))
expect _ _ = typeError []

inspect : Term → Term → TC ⊤
inspect (def (quote PathP) (_ ∷ _ ∷ arg _ x ∷ _ ∷ [])) h =
  bindTC (normalise x) λ v → expect v h
inspect _ _ = typeError []

macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote Box.value ∷ []) (
    bindTC (inferType h) λ t → bindTC (reduce t) λ v → inspect v h)

test : Box.value (box 7) ≡ |}
        ^ right ^ "\ntest = solve\n"
      in
      accepts ~bare:true (program "idPath" "7");
      rejects ~bare:true (program "idPath" "9") "wrong proof";
      rejects ~bare:true (program "Box.value" "7") "wrong proof");
  it "should reject obligations still blocked when noConstraints returns"
    (fun () ->
      let program input =
        header
        ^ {|
P : Bool → Set
P true = Bool
P false = Bool
f : (b : Bool) → P b
f true = true
f false = false
g : Bool → ℕ
g _ = 0
macro
  fill : Term → TC ⊤
  fill h = noConstraints (unify h
    (def (quote g) (vArg (def (quote f) (vArg |}
        ^ input ^ " ∷ [])) ∷ [])))\nanswer : ℕ\nanswer = fill\n"
      in
      accepts (program "(con (quote true) [])");
      rejects (program "unknown") "noConstraints with pending obligations");
  it "should expose and reapply the default definition reduction setting"
    (fun () ->
      let source action =
        header
        ^ {|
open import Agda.Builtin.Sigma using (Σ; _,_)

seven : ℕ
seven = 7

expect : Term → Term → TC ⊤
expect (lit (nat 7)) h = unify h (lit (nat 7))
expect _ _ = typeError []

inspect : Σ Bool (λ _ → List Name) → Term → TC ⊤
inspect (false , []) h = bindTC (normalise (def (quote seven) [])) (λ v → expect v h)
inspect _ h = typeError []

macro
  supply : Term → TC ⊤
  supply h = bindTC askReduceDefs λ options →
    |}
        ^ action
        ^ {|
value : ℕ
value = supply
result : value ≡ 7
result = refl
|}
      in
      accepts (source "withReduceDefs options (inspect options h)");
      accepts
        (source
           "withReduceDefs (false , []) (bindTC askReduceDefs λ current → \
            inspect current h)");
      accepts
        (source
           "catchTC (withReduceDefs options (bindTC (unify h (lit (nat 9))) λ \
            _ → typeError [])) (inspect options h)");
      let restricted action =
        rejects (source action) "unsupported: restricted definition reduction"
      in
      restricted "withReduceDefs (true , []) (inspect options h)";
      restricted "withReduceDefs (false , quote seven ∷ []) (inspect options h)";
      restricted
        "catchTC (withReduceDefs (false , quote seven ∷ []) (inspect options \
         h)) (inspect options h)");
  it "should resolve the instance selecting the next TC action" (fun () ->
      let source instances action =
        header
        ^ {|
record Choice : Set where
  constructor choice
  field flag : Bool

choose : Bool → Term → TC ⊤
choose true h = unify h (lit (nat 7))
choose false h = unify h (lit (nat 3))

module _ ⦃ c : Choice ⦄ where
  macro
    pick : Term → TC ⊤
    pick h = bindTC getContext λ _ → |}
        ^ action ^ "\n" ^ instances
        ^ {|
f : ℕ → ℕ
f x = pick
law : f zero ≡ 7
law = refl
|}
      in
      let action = "choose (Choice.flag c) h" in
      let selected =
        "instance\n  selected : Choice\n  selected = choice true\n"
      in
      accepts (source selected action);
      accepts
        (source selected
           ("catchTC (bindTC (unify h (lit (nat 9))) λ _ → typeError []) ("
          ^ action ^ ")"));
      rejects
        (source "instance\n  other : Choice\n  other = choice false\n" action)
        "3 ≡ 3 !=< 3 ≡ 7";
      rejects (source "" action) "No instance of type Choice";
      rejects
        (source
           (selected ^ "  other : Choice\n  other = choice false\n")
           action)
        "withheld reflection";
      rejects (source selected "choose _ h") "unsolved metavariable");
  it "should normalise plain partial calls but keep blocked and sealed heads"
    (fun () ->
      let source =
        header
        ^ {|
first : ℕ → ℕ → ℕ → ℕ
first x y z = x
matchOn : ℕ → ℕ → ℕ
matchOn x zero = x
matchOn x (suc y) = y
opaque
  secret : ℕ → ℕ
  secret x = x

observe : Term → Term → TC ⊤
observe (lam visible (abs _ (lit (nat n)))) h = unify h (lit (nat n))
observe (def _ _) h = unify h (lit (nat 0))
observe _ _ = typeError []
macro
  read : Term → Term → TC ⊤
  read t h = bindTC (normalise t) λ v → observe v h

test : read (first 3 7) ≡ 3
test = refl
blocked : read (matchOn 9) ≡ 0
blocked = refl
sealed : read secret ≡ 0
sealed = refl
|}
      in
      accepts source;
      rejects (source ^ "wrong : read (first 3 7) ≡ 7\nwrong = refl\n") "!=<");
  it "should preserve hidden binders when normalising a partial application"
    (fun () ->
      let source =
        header
        ^ {|
pick : ℕ → {k : ℕ} → ℕ → ℕ
pick n {k} m = k
shape : Term → Term → TC ⊤
shape (lam hidden (abs _ (lam visible (abs _ (var 1 []))))) h = unify h (lit (nat 1))
shape _ h = unify h (lit (nat 0))
macro
  inspect : Term → Term → TC ⊤
  inspect t h = bindTC (normalise t) λ v → shape v h
ok : inspect (pick 2) ≡ 1
ok = refl
|}
      in
      accepts source;
      rejects (source ^ "wrong : inspect (pick 2) ≡ 0\nwrong = refl\n") "!=<");
  it "should check inferred macro types and quote arguments of aliases"
    (fun () ->
      let alias =
        header
        ^ {|
doCopy : Term → Term → TC ⊤
doCopy x h = unify x h
macro
  copy = doCopy
answer : ℕ
answer = copy 4
|}
      in
      accepts (alias ^ "ok : answer ≡ 4\nok = refl\n");
      rejects (alias ^ "bad : answer ≡ 5\nbad = refl\n") "!=<";
      rejects
        (header ^ "macro\n  copy = zero\n")
        "Result type of a macro must be Term → TC ⊤");
  it "should preserve distinct macro operands that compute the same value"
    (fun () ->
      let program domain first operation =
        header
        ^ {|
open import Agda.Primitive using (Setω)
data Fields : Setω where
  fieldAt : ℕ → Fields
second : Term → Term → TC ⊤
second (def _ (_ ∷ arg _ y ∷ [])) h = unify h y
second _ _ = typeError []
first : ℕ → ℕ → |}
        ^ domain ^ "\nfirst x y = " ^ first ^ "\nmacro\n  read : " ^ domain
        ^ " → Term → TC ⊤\n  read n h = bindTC (" ^ operation
        ^ {| n) λ t → second t h
left : read (first 0 3) ≡ 3
left = refl
right : read (first 0 7) ≡ 7
right = refl
|}
      in
      List.iter
        (fun source ->
          accepts
            (source
           ^ "local : ∀ x y → read (first y (suc x)) ≡ suc x\n\
              local x y = refl\n");
          rejects
            (source
           ^ "bad : ∀ x y → read (first y (suc x)) ≡ suc y\nbad x y = refl\n")
            "!=<";
          rejects (source ^ "bad : read (first 0 7) ≡ 3\nbad = refl\n") "!=<")
        [ program "ℕ" "x" "quoteTC"; program "Fields" "fieldAt x" "quoteωTC" ]);
  it "should inspect a nested constructor and replay its inferred field type"
    (fun () ->
      let program =
        header
        ^ {|
data Box : Set₁ where
  pack : {A : Set} → A → ℕ → Box
  wrap : Box → Box
pass : Term → Term → TC ⊤
pass t@(con _ (arg _ (con _ (arg _ _ ∷ arg _ _ ∷ arg _ (lit (nat 7)) ∷ [])) ∷ [])) h = unify h t
pass _ _ = typeError (strErr "expected seven" ∷ [])
copy : Box → Term → TC ⊤
copy b h = bindTC (quoteTC b) λ t → pass t h
macro
  copyBox = copy
|}
      in
      let check pair =
        program ^ "ok : copyBox (wrap (pack " ^ pair
        ^ ")) ≡ wrap (pack 3 7)\nok = refl\n"
      in
      accepts (check "3 7");
      rejects (check "3 6") "expected seven";
      rejects (check "5 7") "!=<");
  it "should detect an escaping variable under a sealed head in catchTC"
    (fun () ->
      accepts
        (header
       ^ {|
abstract
  F : Set → Set
  F X = X
constant : Set → Set → Set
constant A _ = A
macro
  test : Term → Term → TC ⊤
  test t hole = catchTC
    (bindTC (checkType unknown (agda-sort (lit 0))) λ A →
     bindTC (unify t (def (quote constant) (vArg A ∷ []))) λ _ → unify hole (lit (nat 0)))
    (unify hole (lit (nat 1)))
answer : test (λ (X : Set) → F X) ≡ 1
answer = refl
constantAnswer : test (λ (X : Set) → F ℕ) ≡ 0
constantAnswer = refl
|}
        ));
  it "should preserve hidden record parameters through inferType and normalise"
    (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Nat
record R {A : Set} (B : A → Set) : Set where
  field
    x : A
    y : B x
inspect : Term → TC ⊤
inspect (pi (arg (arg-info hidden _) _) _) = returnTC tt
inspect _ = typeError []
z : Nat
z = unquote λ h → bindTC (inferType (def (quote R) [])) λ t →
  bindTC (normalise t) λ t′ →
  bindTC (inspect t′) λ _ → unify h (lit (nat 0))
vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))
f : {A : Set} → A → {B : Set} → B → B
f _ b = b
partial : Nat
partial = unquote λ h →
  bindTC (inferType (def (quote f) (vArg (lit (nat 0)) ∷ []))) λ t →
  bindTC (normalise t) λ t′ →
  bindTC (inspect t′) λ _ → unify h (lit (nat 0))
|})
