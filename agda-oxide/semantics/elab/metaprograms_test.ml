let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "metaprograms" @@ fun it ->
  let header =
    String.concat "\n"
      [
        "open import Agda.Builtin.Unit";
        "open import Agda.Builtin.Reflection";
        "open import Agda.Builtin.String";
        "vArg : {A : Set} → A → Arg A";
        "vArg = arg (arg-info visible (modality relevant quantity-ω))";
        "";
      ]
  in
  let run tactic = header ^ "x : ℕ\nx = unquote (λ h → " ^ tactic ^ ")\n" in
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
|});
  it "should check the sort and indices of a reflected large type" (fun () ->
      let build index =
        header
        ^ {|
open import Agda.Primitive using (Setω)
data Large : ℕ → Setω where
  point : Large 1

built : Large 1
built = unquote λ h →
  bindTC (checkType unknown (def (quote Large) (vArg (lit (nat |}
        ^ index
        ^ {|)) ∷ []))) λ d →
  bindTC (unify d (con (quote point) [])) λ _ →
  unify h d
|}
      in
      accepts (build "1");
      rejects (build "2") "Large 1 !=< Large 2";
      rejects
        (header
       ^ {|
a : ℕ
a = 1
bad : ℕ
bad = unquote λ h → bindTC (checkType unknown (def (quote a) [])) λ _ → unify h (lit (nat 1))
|}
        )
        "is not a sort");
  it "should check a reflected hole type against a supplied sort" (fun () ->
      let source index =
        header
        ^ {|
open import Agda.Primitive using (Setω)
data Large : ℕ → Setω where
  point : Large 1
macro
  build : Term → TC ⊤
  build h =
    bindTC (inferType h) λ goal →
    bindTC (unify (def (quote Large) (vArg (lit (nat |}
        ^ index
        ^ {|)) ∷ [])) goal) λ _ →
    unify h (con (quote point) [])
built = build
check : Large 1
check = built
|}
      in
      accepts (source "1");
      rejects (source "2") "Large 1 !=< Large 2");
  it "should check reflected products over universe levels" (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Primitive
vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))
family : Term
family = pi (vArg (def (quote Level) [])) (abs "ℓ" (agda-sort (set (var 0 []))))
unquoteDecl F = declarePostulate (vArg F) family
test : (ℓ : Level) → Set ℓ
test = F
|});
  it "should keep unknown reflected sorts outside catchTC recovery" (fun () ->
      rejects ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Nat
z : Nat
z = unquote λ h → catchTC
  (bindTC (inferType unknown) λ t → bindTC (normalise t) λ _ → unify h (lit (nat 0)))
  (unify h (lit (nat 1)))
|}
        "unsupported: the sort of a reflected type: an unsolved metavariable");
  it "should reflect and unquote canonical float literals" (fun () ->
      accepts
        (header
       ^ {|
open import Agda.Builtin.Float
p : quoteTerm 1.25 ≡ lit (float 1.25)
p = refl
f : Float
f = unquote (λ h → unify h (lit (float 1.25)))
q : f ≡ 1.25
q = refl
|}
        ));
  it "should run tactics as pinned Agda does" (fun () ->
      (* Agda 2.8.0 accepts the same file. *)
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Maybe
open import Agda.Builtin.Unit
open import Agda.Builtin.Reflection

vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))

id : {A : Set} → A → A
id x = x

u1 : Nat
u1 = unquote (λ h → unify h (def (quote id) (vArg (lit (nat 1)) ∷ [])))
u1-ok : u1 ≡ 1
u1-ok = refl
u2 : Maybe Nat
u2 = unquote (λ h → unify h (con (quote just) (vArg (lit (nat 1)) ∷ [])))
u2-ok : u2 ≡ just 1
u2-ok = refl
u3 : Nat → Nat
u3 = unquote (λ h → unify h (lam visible (abs "x" (con (quote suc) (vArg (var 0 []) ∷ [])))))
u3-ok : u3 2 ≡ 3
u3-ok = refl
u4 : Set
u4 = unquote (λ h → unify h (pi (vArg (def (quote Nat) [])) (abs "_" (def (quote Nat) []))))
u4-ok : u4 ≡ (Nat → Nat)
u4-ok = refl
u5 : Nat
u5 = unquote (λ h → catchTC (bindTC (unify h (lit (nat 1))) (λ _ → typeError [])) (unify h (lit (nat 2))))
u5-ok : u5 ≡ 2
u5-ok = refl
u6 : Set₁
u6 = unquote (λ h → unify h (agda-sort (lit 0)))
u6-ok : u6 ≡ Set
u6-ok = refl
u7 : {A : Set} → A → A
u7 = unquote (λ h → unify h (lam visible (abs "x" (var 0 []))))
u8 : Nat
u8 = unquote (λ h → bindTC (returnTC 4) (λ n → unify h (lit (nat n))))
u8-ok : u8 ≡ 4
u8-ok = refl
|});
  it "should check the terms that a tactic unifies" (fun () ->
      rejects (run "unify h (lit (string \"three\"))") "!=<";
      rejects (run "unify h unknown") "unsolved";
      rejects (run "returnTC tt") "unsolved";
      rejects (run "unify h (var 0 [])") "a reflected variable is out of scope";
      rejects
        (run "unify h (def (quote zero) [])")
        "def applied to a constructor";
      rejects
        (run "unify h (con (quote ℕ) [])")
        "con applied to a name that is no constructor";
      rejects (run "unify (lit (nat 1)) (lit (nat 2))") "1 != 2");
  it "should unquote the primitive sort with a checked level" (fun () ->
      accepts
        (header
       ^ {|
open import Agda.Primitive renaming (Set to Universe)
levelled : Set₂
levelled = unquote (λ h → unify h (def (quote Universe) (vArg (def (quote lsuc) (vArg (def (quote lzero) []) ∷ [])) ∷ [])))
computed : levelled ≡ Set₁
computed = refl
plain : Set₁
plain = unquote (λ h → unify h (def (quote Set) []))
computed₀ : plain ≡ Set
computed₀ = refl
checkPrimitive : Definition → Term → TC ⊤
checkPrimitive prim-fun h = unify h (lit (nat 7))
checkPrimitive _ _ = typeError []
observed : ℕ
observed = unquote (λ h → bindTC (getDefinition (quote Universe)) (λ d → checkPrimitive d h))
|}
        );
      rejects
        (header
       ^ {|
bad : Set₁
bad = unquote (λ h → unify h (def (quote Set) (vArg (lit (nat 0)) ∷ [])))
|}
        )
        "Level");
  it "should unquote each form of term" (fun () ->
      accepts
        (header
       ^ {|open import Agda.Builtin.Char
open import Agda.Builtin.Word
open import Agda.Primitive
appHidden : ({n : ℕ} → ℕ) → ℕ
appHidden f = f {1}
hiddenArgument : ℕ
hiddenArgument = unquote (λ h → unify h (def (quote appHidden) (vArg (lam hidden (abs "n" (var 0 []))) ∷ [])))
appInstance : ({{n : ℕ}} → ℕ) → ℕ
appInstance f = f {{2}}
instanceArgument : ℕ
instanceArgument = unquote (λ h → unify h (def (quote appInstance) (vArg (lam instance′ (abs "n" (var 0 []))) ∷ [])))
instance-ok : instanceArgument ≡ 2
instance-ok = refl
app : ({A : Set} → A → A) → ℕ
app f = f 1
inserted : ℕ
inserted = unquote (λ h → unify h (def (quote app) (vArg (lam visible (abs "x" (var 0 []))) ∷ [])))
inserted-ok : inserted ≡ 1
inserted-ok = refl
setTerm : Set₁
setTerm = unquote (λ h → unify h (agda-sort (set (def (quote lzero) []))))
set-ok : setTerm ≡ Set
set-ok = refl
set₁ : Set₂
set₁ = unquote (λ h → unify h (agda-sort (lit 1)))
set₁-ok : set₁ ≡ Set₁
set₁-ok = refl
character : Char
character = unquote (λ h → unify h (lit (char 'a')))
character-ok : character ≡ 'a'
character-ok = refl
named : Name
named = unquote (λ h → unify h (lit (name (quote ℕ))))
named-ok : named ≡ quote ℕ
named-ok = refl
first : ℕ
first = unquote (λ h → catchTC (unify h (lit (nat 1))) (unify h (lit (nat 2))))
first-ok : first ≡ 1
first-ok = refl
|}
        ));
  it "should reject reflected values that are not canonical" (fun () ->
      List.iter
        (fun (declaration, tactic, message) ->
          rejects
            (header
           ^ "open import Agda.Builtin.Float\nopen import Agda.Builtin.Word\n"
           ^ declaration ^ "\nx : ℕ\nx = unquote (λ h → " ^ tactic ^ ")\n")
            message)
        [
          ("postulate t : Term", "unify h t", "non-canonical term");
          ( "postulate ps : List (Arg Term)",
            "unify h (def (quote _+_) ps)",
            "non-canonical list" );
          ( "postulate n : ℕ",
            "unify h (var n [])",
            "non-canonical natural number" );
          ("postulate f : Name", "unify h (def f [])", "non-canonical name");
          ( "postulate v : Visibility",
            "unify h (lam v (abs \"x\" unknown))",
            "non-canonical visibility" );
          ( "postulate m : Modality",
            "unify h (def (quote _+_) (arg (arg-info visible m) unknown ∷ []))",
            "non-canonical modality" );
          ( "postulate i : ArgInfo",
            "unify h (def (quote _+_) (arg i unknown ∷ []))",
            "non-canonical argument information" );
          ( "postulate a : Arg Term",
            "unify h (def (quote _+_) (a ∷ []))",
            "non-canonical argument" );
          ( "postulate a : Arg Term",
            "unify h (pi a (abs \"x\" unknown))",
            "non-canonical function type" );
          ( "postulate s : String",
            "unify h (pi (vArg unknown) (abs s unknown))",
            "non-canonical string" );
          ("postulate l : Literal", "unify h (lit l)", "non-canonical literal");
          ("postulate n : ℕ", "unify h (lit (nat n))", "non-canonical literal");
          ( "",
            "unify h (lit (word64 (primWord64FromNat 3)))",
            "unsupported: unquoting this literal" );
          ( "postulate f : Float",
            "unify h (lit (float f))",
            "non-canonical literal" );
          ( "postulate p : ErrorPart",
            "typeError (p ∷ [])",
            "non-canonical error part" );
          ("", "unify h (agda-sort (lit 2000000))", "");
        ];
      rejects
        (header
       ^ "module _ (m : TC ⊤) where\n  x : ℕ\n  x = unquote (λ h → m)\n")
        "non-canonical type checking computation");
  it "should report failures and refuse what it cannot run" (fun () ->
      rejects
        (run
           "typeError (strErr \"no \" ∷ nameErr (quote ℕ) ∷ termErr (lit (nat \
            1)) ∷ [])")
        "no Nat";
      rejects
        (header ^ "postulate m : TC ⊤\nx : ℕ\nx = unquote (λ h → m)\n")
        "Cannot unquote non-canonical type checking computation";
      rejects
        (run "bindTC (blockTC (blockerAll [])) (λ _ → returnTC tt)")
        "unsupported: the TC operation blockTC";
      rejects
        (run "unify h (pat-lam (clause [] [] unknown ∷ []) [])")
        "unsupported: unquoting a pattern-matching lambda";
      rejects
        (run "unify h (pat-lam (absurd-clause [] (vArg (var 0) ∷ []) ∷ []) [])")
        "unsupported: unquoting a pattern-matching lambda";
      rejects
        (run
           "unify h (pat-lam (absurd-clause [] (vArg (absurd 0) ∷ []) ∷ []) \
            (vArg unknown ∷ []))")
        "unsupported: unquoting a pattern-matching lambda";
      rejects (run "_")
        "unsupported: a metaprogram that waits for a metavariable";
      rejects ~options:"{-# OPTIONS --cubical #-}\n"
        (header
       ^ "open import Agda.Primitive.Cubical\n\
          x : ℕ → ℕ\n\
          x = unquote (λ h → unify h (def (quote primTransp) []))\n")
        "unsupported: a cubical Kan operation in a reflected term";
      rejects
        (run
           "unify h (def (quote _+_) (arg (arg-info visible (modality \
            irrelevant quantity-ω)) (lit (nat 1)) ∷ []))")
        "unsupported: unquoting an irrelevant or erased argument";
      (* Agda 2.8.0 rejects it too: [(x : _) → _ !=< Nat]. *)
      rejects (run "unify h (lam visible (abs \"x\" (var 0 [])))") "!=< Nat";
      rejects
        (run "unify h (pat-lam [] [])")
        "unsupported: unquoting a pattern-matching lambda";
      rejects
        (header
       ^ "bad : Term → TC ⊤\n\
          bad (meta m _) = unify (meta m (vArg unknown ∷ [])) (lit (nat 1))\n\
          bad _ = returnTC tt\n\
          x : ℕ\n\
          x = unquote bad\n")
        "unsupported: unquoting a metavariable other than the hole";
      rejects
        (run "unify h (agda-sort unknown)")
        "unsupported: unquoting this sort";
      rejects "x : ℕ\nx = unquote zero\n" "builtin (Agda.Builtin.Reflection)";
      (* A failure that is a refusal is not caught. *)
      rejects
        (run
           "catchTC (bindTC (blockTC (blockerAll [])) (λ _ → returnTC tt)) \
            (unify h (lit (nat 1)))")
        "unsupported: the TC operation blockTC");
  it "should check termination through the terms that tactics build" (fun () ->
      (* Pinned Agda 2.8.0 gives each of these verdicts: the termination
         checker sees the term that the tactic unified with the hole. *)
      let call name argument =
        "unify h (def (quote " ^ name ^ ") " ^ argument ^ ")"
      in
      accepts
        (header
       ^ "count : ℕ → ℕ\ncount zero = zero\ncount (suc n) = unquote (λ h → "
        ^ call "count" "(vArg (var 0 []) ∷ [])"
        ^ ")\n");
      let loops body = rejects (header ^ body) "termination checking failed" in
      loops ("loop : ⊥\nloop = unquote (λ h → " ^ call "loop" "[]" ^ ")\n");
      loops
        ("f : ℕ → ⊥\nf n = unquote (λ h → "
        ^ call "f" "(vArg (var 0 []) ∷ [])"
        ^ ")\n");
      loops
        ("ping : ⊥\npong : ⊥\nping = pong\npong = unquote (λ h → "
       ^ call "ping" "[]" ^ ")\n");
      (* The call may come from a handler or a continuation. *)
      loops
        ("loop : ⊥\nloop = unquote (λ h → catchTC (typeError []) ("
       ^ call "loop" "[]" ^ "))\n");
      loops
        "loop : ⊥\n\
         loop = unquote (λ h → bindTC (returnTC (def (quote loop) [])) (λ t → \
         unify h t))\n";
      (* A growing argument under a reflected lambda. *)
      loops
        "g : ℕ → ⊥\n\
         g = unquote (λ h → unify h (lam visible (abs \"n\" (def (quote g) \
         (vArg (con (quote suc) (vArg (var 0 []) ∷ [])) ∷ [])))))\n");
  it "should quote what it unquotes as pinned Agda does" (fun () ->
      (* Record 0538: quote after unquote is the identity on reflected
         terms. Pinned Agda 2.8.0 accepts this module. Each reflected term
         is unquoted under binders and quoted back, including the
         eta-contracted reflection of a successor function. *)
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Unit

give : Term → Term → TC ⊤
give t hole = unify hole t

vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))

_ : quoteTerm (λ (n : Nat) → suc n) ≡ con (quote suc) []
_ = refl

_ : quoteTerm (λ (n : Nat) → unquote (give (var 0 [])) + 1)
    ≡ quoteTerm (λ (n : Nat) → n + 1)
_ = refl

_ : quoteTerm (λ (f : Nat → Nat) (n : Nat) →
      unquote (give (var 1 (vArg (var 0 []) ∷ []))))
    ≡ quoteTerm (λ (f : Nat → Nat) (n : Nat) → f n)
_ = refl

_ : quoteTerm (λ (n : Nat) → unquote (give (def (quote _+_)
      (vArg (var 0 []) ∷ vArg (lit (nat 7)) ∷ []))))
    ≡ quoteTerm (λ (n : Nat) → n + 7)
_ = refl

_ : quoteTerm (unquote (give (quoteTerm 7))) ≡ lit (nat 7)
_ = refl

_ : quoteTerm (unquote (give (quoteTerm (suc (suc zero)))))
    ≡ quoteTerm (suc (suc zero))
_ = refl

_ : quoteTerm (unquote (give (con (quote suc) (vArg (lit (nat 1)) ∷ []))))
    ≡ con (quote suc) (vArg (lit (nat 1)) ∷ [])
_ = refl
|});
  it "should keep reflected Nat constructors apart from literals" (fun () ->
      (* Unquoting [suc] applied to a constructor or a literal keeps the
         constructor form, so quoting it back does not give a literal.
         Pinned Agda 2.8.0 rejects both modules; agx used to accept the
         first. *)
      let module_ claim =
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Unit

give : Term → Term → TC ⊤
give t hole = unify hole t

vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))

_ : quoteTerm (unquote (give |}
        ^ claim ^ {|)) ≡ lit (nat 2)
_ = refl
|}
      in
      rejects ~bare:true (module_ "(quoteTerm (suc (suc zero)))") "lit (nat 2)";
      rejects ~bare:true
        (module_ "(con (quote suc) (vArg (lit (nat 1)) ∷ []))")
        "lit (nat 2)");
  (* Agda 2.8.0 accepts the same file, warning that the tactic of
     [explicit] is ignored. *)
  let tactics =
    {|
{-# OPTIONS --erasure #-}
module test where
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Unit
open import Agda.Builtin.Reflection
open import Agda.Builtin.Sigma
data ⊥ : Set where

defaultTo : ℕ → Term → TC ⊤
defaultTo n h = unify h (lit (nat n))

three : {@(tactic defaultTo 3) n : ℕ} → ℕ
three {n} = n
three-ok : three ≡ 3
three-ok = refl
given : three {4} ≡ 4
given = refl

double : (x : ℕ) {@(tactic defaultTo x) y : ℕ} → ℕ
double x {y} = x + y
double-ok : double 4 ≡ 8
double-ok = refl

explicit : (@(tactic defaultTo 1) n : ℕ) → ℕ
explicit n = n
explicit-ok : explicit 2 ≡ 2
explicit-ok = refl

record Pair : Set where
  constructor mkPair
  field
    first : ℕ
    @(tactic defaultTo first) {second} : ℕ
open Pair
copied : mkPair 3 ≡ mkPair 3 {3}
copied = refl
built : second (record { first = 5 }) ≡ 5
built = refl
byCopattern : Pair
byCopattern .first = 6
byCopattern-ok : second byCopattern ≡ 6
byCopattern-ok = refl

len : {A : Set} → List A → ℕ
len [] = 0
len (_ ∷ xs) = suc (len xs)

count : Term → TC ⊤
count h = bindTC getContext λ Γ → unify h (lit (nat (len Γ)))

sized : {@(tactic count) n : ℕ} → ℕ
sized {n} = n
inside : ℕ → ℕ → ℕ
inside a zero = sized
inside a (suc b) = sized
inside-ok : inside 1 0 ≡ 1
inside-ok = refl
inside-ok2 : inside 1 1 ≡ 2
inside-ok2 = refl


pattern vArg x = arg (arg-info visible (modality relevant quantity-ω)) x
infixr 0 _$_
_$_ : {a b : Set} → (a → b) → a → b
f $ x = f x
refute : ℕ → Term
refute i = def (quote _$_)
  (vArg (pat-lam (absurd-clause [] (vArg (absurd 0) ∷ []) ∷ []) [])
   ∷ vArg (var i []) ∷ [])
try : ℕ → Term → TC ⊤
try zero _ = typeError (strErr "no empty variable" ∷ [])
try (suc n) h = catchTC (unify h (refute n)) (try n h)
impossible : Term → TC ⊤
impossible h = bindTC getContext λ Γ → try (len Γ) h
error : {A : Set} {@0 @(tactic impossible) i : ⊥} → A
error {i = ()}

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A
IsJust : {A : Set} → Maybe A → Set
IsJust nothing = ⊥
IsJust (just _) = ⊤
fromJust : {A : Set} (x : Maybe A) → @0 {IsJust x} → A
fromJust nothing = error
fromJust (just x) = x
skip : ℕ → @0 ⊥ → ℕ
skip n b = error
|}
  in
  it "should run the tactics of omitted arguments as pinned Agda does"
    (fun () ->
      accepts ~bare:true tactics;
      (* Agda 2.8.0 fails the same way. *)
      rejects ~bare:true
        (tactics ^ "\nnone : ℕ → ℕ\nnone n = error\n")
        "no empty variable";
      (* Agda reflects the unreduced types of the context; agx withholds
         them. *)
      rejects ~bare:true
        (tactics
       ^ "\n\
          isNat : Term → ℕ\n\
          isNat (def (quote ℕ) []) = 1\n\
          isNat _ = 2\n\
          firstType : Term → TC ⊤\n\
          firstType h = bindTC getContext λ where\n\
         \  ((_ , arg _ t) ∷ _) → unify h (lit (nat (isNat t)))\n\
         \  [] → unify h (lit (nat 0))\n\
          typed : {@(tactic firstType) n : ℕ} → ℕ\n\
          typed {n} = n\n\
          x : ℕ → ℕ\n\
          x b = typed\n")
        "unsupported: a metaprogram that inspects a withheld reflection";
      rejects ~bare:true
        (tactics
       ^ "\n\
          shown : Term → TC ⊤\n\
          shown h = bindTC getContext λ where\n\
         \  ((_ , arg _ t) ∷ _) → typeError (termErr t ∷ [])\n\
         \  [] → unify h (lit (nat 0))\n\
          typed : {@(tactic shown) n : ℕ} → ℕ\n\
          typed {n} = n\n\
          x : ℕ → ℕ\n\
          x b = typed\n")
        "unsupported: an error that shows a term once a reflection is withheld";
      ());
  it "should refuse tactics where Agda does not run them" (fun () ->
      let header =
        header ^ "d : ℕ → Term → TC ⊤\nd n h = unify h (lit (nat n))\n"
      in
      rejects
        (header ^ "f : {n : ℕ} → ℕ\nf = λ {@(tactic d 1) n} → n\n")
        "The @tactic attribute is not allowed here";
      accepts (header ^ "f : ℕ → ℕ\nf = λ (@(tactic d 1) n) → n\n");
      rejects
        (header ^ "data D {@(tactic d 1) n : ℕ} : Set where\n")
        "The @tactic attribute is not allowed here";
      accepts (header ^ "data D (@(tactic d 1) n : ℕ) : Set where\n");
      rejects (header ^ "bad : {@(tactic 3) n : ℕ} → ℕ\nbad {n} = n\n") "!=<";
      rejects
        (header ^ "f : .{@(tactic d 1) n : ℕ} → ℕ\nf = 2\n")
        "unsupported: a tactic on an irrelevant argument";
      rejects
        (header ^ "@(tactic d 1) f : ℕ\nf = 1\n")
        "unsupported: a tactic attribute outside a record's fields";
      rejects
        (header ^ "postulate\n  @(tactic d 1) f : ℕ\n")
        "unsupported: a tactic attribute outside a record's fields";
      rejects
        (header ^ "mutual\n  @(tactic d 1) f : ℕ\n  f = 1\n")
        "unsupported: a tactic attribute outside a record's fields";
      rejects
        (header ^ "data D : Set where\n  @(tactic d 1) c : D\n")
        "unsupported: a tactic attribute outside a record's fields";
      rejects
        (header
       ^ "three : {@(tactic d 3) n : ℕ} → ℕ\n\
          three {n} = n\n\
          x : three ≡ 4\n\
          x = refl\n")
        "!=");
  it "should apply macros and run the TC operations as pinned Agda does"
    (fun () ->
      (* Agda 2.8.0 accepts the same file. *)
      accepts ~bare:true
        {|module test where
open import Agda.Builtin.Nat using (zero; suc; _+_; _*_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Unit
open import Agda.Builtin.Sigma
open import Agda.Builtin.String
open import Agda.Builtin.Reflection

pattern vArg x = arg (arg-info visible (modality relevant quantity-ω)) x

len : {A : Set} → List A → ℕ
len [] = 0
len (_ ∷ xs) = suc (len xs)

postulate
  Secret : Set
  oracle : (A : Set) → A

macro
  byOracle : Term → TC ⊤
  byOracle hole = bindTC (inferType hole) λ goal → unify hole (def (quote oracle) (vArg goal ∷ []))

found : Secret
found = byOracle

checked : ℕ
checked = unquote λ h → bindTC (checkType (lit (nat 3)) (def (quote ℕ) [])) (unify h)
checked-ok : checked ≡ 3
checked-ok = refl

normal : ℕ
normal = unquote λ h → bindTC (normalise (def (quote _+_) (vArg (lit (nat 2)) ∷ vArg (lit (nat 3)) ∷ []))) (unify h)
normal-ok : normal ≡ 5
normal-ok = refl

reduced : ℕ
reduced = unquote λ h → bindTC (reduce (def (quote _*_) (vArg (lit (nat 2)) ∷ vArg (lit (nat 3)) ∷ []))) (unify h)
reduced-ok : reduced ≡ 6
reduced-ok = refl

round : ℕ
round = unquote λ h → bindTC (quoteTC (2 + 3)) λ t → bindTC (unquoteTC {A = ℕ} t) λ n → bindTC (quoteTC (suc n)) (unify h)
round-ok : round ≡ 6
round-ok = refl

typeOf : Set₁
typeOf = unquote λ h → bindTC (getType (quote len)) (unify h)
typeOf-ok : typeOf ≡ ({A : Set} → List A → ℕ)
typeOf-ok = refl

record Pair : Set where
  constructor _,,_
  field
    fst′ : ℕ
    {snd′} : Bool

data Two : Set where
  one two : Two

countCons : Name → ℕ
countCons _ = 0

kind : Definition → ℕ
kind (data-type pars cs) = 10 * pars + len cs
kind (record-type c fs) = 100 + len fs
kind (data-cons d q) = 200
kind axiom = 300
kind prim-fun = 400
kind (function cs) = 500

defKind : Name → Term → TC ⊤
defKind n h = bindTC (getDefinition n) λ d → unify h (lit (nat (kind d)))

k1 : unquote (defKind (quote Two)) ≡ 2
k1 = refl
k2 : unquote (defKind (quote Pair)) ≡ 102
k2 = refl
k3 : unquote (defKind (quote one)) ≡ 200
k3 = refl
k4 : unquote (defKind (quote Secret)) ≡ 300
k4 = refl
k5 : unquote (defKind (quote primStringAppend)) ≡ 400
k5 = refl
k6 : unquote (defKind (quote len)) ≡ 500
k6 = refl
k7 : unquote (defKind (quote List)) ≡ 22
k7 = refl

recordCon : Name → Term → TC ⊤
recordCon n h = bindTC (getDefinition n) λ where
  (record-type c (_ ∷ arg (arg-info v _) f ∷ [])) → unify h (con c (vArg (lit (nat 1)) ∷ arg (arg-info v (modality relevant quantity-ω)) (con (quote true) []) ∷ []))
  _ → typeError []
built : Pair
built = unquote (recordCon (quote Pair))
built-ok : built ≡ (_,,_ 1 {true})
built-ok = refl

extended : ℕ → ℕ
extended = unquote λ h → extendContext "x" (vArg (def (quote ℕ) [])) (returnTC tt) >>= λ _ → unify h (lam visible (abs "n" (var 0 [])))
  where
    _>>=_ : {A B : Set} → TC A → (A → TC B) → TC B
    _>>=_ = bindTC
extended-ok : extended 4 ≡ 4
extended-ok = refl

ask : Bool
ask = unquote λ h → withNormalisation true (bindTC askNormalisation λ b → bindTC (quoteTC b) (unify h))
ask-ok : ask ≡ true
ask-ok = refl

ask2 : Bool
ask2 = unquote λ h → bindTC askNormalisation λ b → bindTC (quoteTC b) (unify h)
ask2-ok : ask2 ≡ false
ask2-ok = refl

isM : Bool
isM = unquote λ h → bindTC (isMacro (quote byOracle)) λ b → bindTC (quoteTC b) (unify h)
isM-ok : isM ≡ true
isM-ok = refl

printed : ℕ
printed = unquote λ h → bindTC (debugPrint "tc" 100 (strErr "x" ∷ [])) λ _ → unify h (lit (nat 1))

inCtx : ℕ
inCtx = unquote λ h → bindTC (inContext (("y" , vArg (def (quote ℕ) [])) ∷ []) getContext) λ Γ → unify h (lit (nat (len Γ)))
inCtx-ok : inCtx ≡ 1
inCtx-ok = refl

macro
  plus : Term → Term → TC ⊤
  plus (def (quote _+_) (a ∷ b ∷ [])) hole = unify hole (def (quote _*_) (a ∷ b ∷ []))
  plus v hole = unify hole v
  named : Name → Term → TC ⊤
  named n hole = unify hole (lit (name n))
  hid : {n : ℕ} → Term → TC ⊤
  hid {n} hole = unify hole (lit (nat n))
  fun : Term → TC ⊤
  fun hole = unify hole (lam visible (abs "x" (var 0 [])))

times : (a b : ℕ) → plus (a + b) ≡ a * b
times a b = refl
nm : named len ≡ quote len
nm = refl
h1 : hid {3} ≡ 3
h1 = refl
applied : fun 4 ≡ 4
applied = refl
|});
  let operations =
    header
    ^ "pattern vArg′ x = arg (arg-info visible (modality relevant quantity-ω)) x\n"
  in
  it "should reject and refuse what pinned Agda rejects or agx withholds"
    (fun () ->
      (* Agda 2.8.0 rejects the first four as agx does and accepts the
         last, which inspects the reflection of a type. *)
      rejects
        (operations
       ^ "y : ℕ\n\
          y = unquote λ h → bindTC (extendContext \"z\" (vArg′ (def (quote ℕ) \
          [])) (unquoteTC {A = ℕ} (var 0 []))) λ n → bindTC (quoteTC n) (unify \
          h)\n")
        "Local variable 'z' escaping in result of extendContext";
      rejects
        (operations ^ "macro\n  m : ℕ → TC ⊤\n  m _ = returnTC tt\n")
        "Result type of a macro must be Term → TC ⊤";
      rejects
        (operations
       ^ "y : ℕ\n\
          y = unquote λ h → bindTC (inferType (lit (string \"3\"))) λ t → \
          unify h t\n")
        "";
      rejects
        (operations
       ^ "macro\n\
         \  m : Term → TC ⊤\n\
         \  m h = unify h (lit (nat 2))\n\
          y : ℕ → ℕ\n\
          y = m\n")
        "!=<";
      (* A macro applied to more arguments than it takes is checked against
         the type before its tactic runs. Agda 2.8.0 rejects the first with
         [String != Nat] and accepts the second. *)
      let identity =
        "macro\n\
        \  idm : Term → TC ⊤\n\
        \  idm h = unify h (lam visible (abs \"x\" (var 0 [])))\n"
      in
      rejects (operations ^ identity ^ "y : ℕ\ny = idm \"s\"\n") "!=< Nat";
      accepts
        (operations ^ identity
       ^ "open import Agda.Builtin.Equality\n\
          y : ℕ\n\
          y = idm 3\n\
          ok : y ≡ 3\n\
          ok = refl\n");
      rejects
        (operations
       ^ "isDef : Term → ℕ\n\
          isDef (def _ _) = 1\n\
          isDef _ = 0\n\
          y : ℕ\n\
          y = unquote λ h → bindTC (inferType h) λ t → unify h (lit (nat \
          (isDef t)))\n")
        "unsupported: a metaprogram that inspects a withheld reflection";
      rejects
        (operations
       ^ "y : Term\n\
          y = unquote λ h → bindTC (inferType (lit (nat 1))) λ t → bindTC \
          (quoteTC t) (unify h)\n")
        "unsupported: quoteTC of a value that holds a withheld term";
      rejects
        (operations
       ^ "y : ℕ\n\
          y = unquote λ h → bindTC (getDefinition (quote suc)) λ where\n\
         \  (data-cons _ q) → bindTC (withNormalisation false (returnTC q)) λ \
          _ → typeError (termErr (lit (nat 1)) ∷ [])\n\
         \  _ → typeError []\n")
        "1";
      rejects
        (operations
       ^ "y : ℕ\n\
          y = unquote λ h → bindTC (withNormalisation (isTrue h) (returnTC \
          tt)) λ _ → unify h (lit (nat 1))\n\
         \  where\n\
         \    postulate isTrue : Term → Bool\n")
        "non-canonical boolean";
      rejects
        (operations
       ^ "y : ℕ\n\
          y = unquote λ h → bindTC (inContext (tt ∷ []) getContext) λ _ → \
          unify h (lit (nat 1))\n")
        "";
      rejects
        (operations
       ^ "postulate a : Arg Term\n\
          z : ℕ\n\
          z = unquote λ h → bindTC (extendContext \"z\" a (returnTC tt)) λ _ → \
          unify h (lit (nat 1))\n")
        "non-canonical argument");
  (* Agda's [insertImplicit] places a macro's arguments. Pinned Agda 2.8.0
     accepts the first module and rejects each of the others. *)
  it "should give a macro's hidden arguments by position or by name" (fun () ->
      let macros =
        operations
        ^ "open import Agda.Builtin.Equality\n\
           macro\n\
          \  hid : {n : ℕ} → Term → TC ⊤\n\
          \  hid {n} hole = unify hole (lit (nat n))\n\
          \  add : {n : ℕ} → Term → Term → TC ⊤\n\
          \  add {n} t hole = unify hole (def (quote _+_) (vArg′ (lit (nat n)) \
           ∷ vArg′ t ∷ []))\n\
          \  named : Name → Term → TC ⊤\n\
          \  named n hole = unify hole (lit (name n))\n"
      in
      accepts
        (macros
       ^ "h : hid {n = 3} ≡ 3\n\
          h = refl\n\
          a : add {n = 2} 4 ≡ 6\n\
          a = refl\n\
          b : add {2} 4 ≡ 6\n\
          b = refl\n");
      (* A name that fits no binder ends the macro's arguments. *)
      rejects (macros ^ "h : hid {k = 3} ≡ 3\nh = refl\n") "is not a function";
      rejects
        (macros ^ "a : add {n = 2} {3} 4 ≡ 6\na = refl\n")
        "Term → Term → TC lzero ⊤ !=< Term → TC lzero ⊤";
      (* A skipped hidden binder leaves its value unsolved for the tactic. *)
      rejects
        (macros ^ "a : add 4 ≡ 4\na = refl\n")
        "unsupported: a metaprogram that waits for a metavariable";
      rejects
        (macros ^ "q : named (suc zero) ≡ quote suc\nq = refl\n")
        "quote needs a defined name");
  it "should refuse to run external commands" (fun () ->
      let exec =
        "open import Agda.Builtin.Reflection.External\n\
         x : ℕ\n\
         x = unquote λ h → bindTC (execTC \"echo\" [] \"\") λ _ → unify h (lit \
         (nat 1))\n"
      in
      (* Agda 2.8.0 rejects the first and accepts the second, whose handler
         catches the error. *)
      rejects (header ^ exec)
        "Option --allow-exec needed to call external commands from macros";
      accepts
        (header
       ^ "open import Agda.Builtin.Reflection.External\n\
          x : ℕ\n\
          x = unquote λ h → catchTC (bindTC (execTC \"echo\" [] \"\") λ _ → \
          unify h (lit (nat 1))) (unify h (lit (nat 2)))\n");
      rejects ~options:"{-# OPTIONS --allow-exec #-}\n" (header ^ exec)
        "unsupported: option --allow-exec";
      rejects ~options:"{-# OPTIONS --safe --allow-exec #-}\n" (header ^ exec)
        "--allow-exec");
  it "should not number the hidden lambdas that unquoting inserts" (fun () ->
      let unquoted body =
        header
        ^ "f : Set → {B : Set} → B → Set\n\
           f = unquote (λ h → unify h (lam visible (abs \"S\" (lam visible \
           (abs \"b\" (var 1 []))))))\n\
           g : Set → {B : Set} → B → B\n\
           g = unquote (λ h → unify h (lam visible (abs \"S\" (lam visible \
           (abs \"b\" (var 0 []))))))\n\
           ok : g ℕ {Bool} true ≡ true\n\
           ok = refl\n" ^ body
      in
      (* Agda 2.8.0 accepts the first and rejects the second with
         [Nat != Bool]. *)
      accepts (unquoted "s : f ℕ {Bool} true ≡ ℕ\ns = refl\n");
      rejects (unquoted "b : f ℕ {Bool} true ≡ Bool\nb = refl\n") "!=<");
  it "should number a written hidden lambda but neither of two inserted ones"
    (fun () ->
      let unquoted body =
        header
        ^ "g : Set → {B C : Set} → B → Set\n\
           g = unquote (λ h → unify h (lam visible (abs \"S\" (lam visible \
           (abs \"b\" (var 1 []))))))\n\
           m : Set → {B : Set} → B → Set\n\
           m = unquote (λ h → unify h (lam visible (abs \"S\" (lam hidden (abs \
           \"B\" (lam visible (abs \"b\" (var 1 []))))))))\n" ^ body
      in
      (* Pinned Agda 2.8.0 accepts the first and rejects the other two with
         [Nat != Bool] and [Bool != Nat]: in [g], [var 1] is [S] past both
         inserted lambdas; in [m], the written [B] is numbered. *)
      accepts
        (unquoted
           "s : g ℕ {Bool} {ℕ} true ≡ ℕ\n\
            s = refl\n\
            b : m ℕ {Bool} true ≡ Bool\n\
            b = refl\n");
      rejects (unquoted "s : g ℕ {Bool} {ℕ} true ≡ Bool\ns = refl\n") "!=<";
      rejects (unquoted "b : m ℕ {Bool} true ≡ ℕ\nb = refl\n") "!=<");
  it "should give a lambda without a known type a function type" (fun () ->
      let identity body =
        header
        ^ "id : {A : Set} → A → A\n\
           id x = x\n\
           lambda : Term → Term\n\
           lambda b = def (quote id) (vArg (lam visible (abs \"x\" b)) ∷ [])\n"
        ^ body
      in
      (* Agda 2.8.0 accepts the first and rejects the others, with
         [Bool !=< Nat] and as a non-canonical abstraction. *)
      accepts
        (identity
           "f : ℕ → ℕ\n\
            f = unquote (λ h → unify h (lambda (var 0 [])))\n\
            ok : f 3 ≡ 3\n\
            ok = refl\n");
      rejects
        (identity
           "g : Bool → Bool\n\
            g = unquote (λ h → unify h (lambda (con (quote suc) (vArg (var 0 \
            []) ∷ []))))\n")
        "!=<";
      rejects
        (identity
           "postulate a : Abs Term\n\
            h : ℕ\n\
            h = unquote (λ h → unify h (lam visible a))\n")
        "non-canonical abstraction");
  let generating =
    header
    ^ "open import Agda.Builtin.Sigma\n\
       hArg : {A : Set} → A → Arg A\n\
       hArg = arg (arg-info hidden (modality relevant quantity-ω))\n\
       natT : Term\n\
       natT = def (quote ℕ) []\n"
  in
  let clause1 telescope patterns body =
    "(clause (" ^ telescope ^ ") (" ^ patterns ^ ") (" ^ body ^ ") ∷ [])"
  in
  let define name clauses =
    name ^ " : ℕ → ℕ\nunquoteDef " ^ name ^ " = defineFun " ^ name ^ " "
    ^ clauses ^ "\n"
  in
  let declared name =
    "unquoteDecl " ^ name
    ^ " = bindTC (quoteTC (ℕ → ℕ)) λ t → bindTC (declareDef (vArg " ^ name
    ^ ") t) λ _ → "
  in
  let identity =
    clause1 "(\"n\" , vArg natT) ∷ []" "vArg (var 0) ∷ []" "var 0 []"
  in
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
      rejects (nested "zero" "term") "not a field");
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
  it "should refuse generation that agx does not support" (fun () ->
      List.iter
        (fun (body, reason) ->
          rejects (generating ^ body) ("unsupported: " ^ reason))
        [
          ( "unquoteDecl x = catchTC (bindTC (quoteTC (ℕ → ℕ)) λ t → \
             declareDef (vArg x) t) (returnTC tt)\n",
            "declareDef inside catchTC" );
          ( "unquoteDecl x = bindTC (getType x) λ _ → returnTC tt\n",
            "a name that is not declared yet" );
          ( "unquoteDecl x = bindTC (quoteTC ℕ) λ t → declareDef (arg \
             (arg-info instance′ (modality relevant quantity-ω)) x) t\n",
            "declaring an instance" );
          ( "f : ℕ → ℕ\nunquoteDecl x = defineFun (quote f) " ^ identity ^ "\n",
            "defining a function that the declaration does not" );
          ( define "p" (clause1 "[]" "vArg (var 0) ∷ []" "lit (nat 0)"),
            "a pattern variable outside the clause telescope" );
          ( define "p" (clause1 "[]" "vArg (lit (nat 300)) ∷ []" "lit (nat 0)"),
            "this literal pattern" );
          ("unquoteDecl data D = returnTC tt\n", "unquoteDecl data");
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

(* Generated macros, unquote, unquoteDecl, and unquoteDef, compared with
   pinned Agda 2.8.0. *)
let () =
  describe "reflection differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* Each template comes right or, one time in four, with one mistake: an
     equation the computation does not meet, a solution of the wrong type,
     a macro argument of the wrong type, or a failing computation. *)
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for d = 0 to pick state 3 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let t ?(type_ = "ℕ") body =
        add (Printf.sprintf "t%d : %s\nt%d = %s\n" d type_ d body)
      in
      let p left right =
        add (Printf.sprintf "p%d : %s ≡ %s\np%d = refl\n" d left right d)
      in
      let td = Printf.sprintf "t%d" d in
      match pick state 18 with
      | 0 -> t ~type_:(pick2 "ℕ" "Bool") "zeroM"
      | 1 ->
          t "sucM 4";
          p td (pick2 "5" "4")
      | 2 -> t (Printf.sprintf "constM %s" (pick2 "3" "true"))
      | 3 ->
          t "catchM";
          p td (pick2 "7" "0")
      | 4 -> t (pick2 "zeroM" "failM")
      | 5 ->
          t "normM (2 + 3)";
          p td (pick2 "5" "6")
      | 6 ->
          t
            (Printf.sprintf "unquote (λ h → unify h (lit (%s)))"
               (pick2 "nat 2" "string \"x\""))
      | 7 ->
          add
            (Printf.sprintf
               "unquoteDecl dd%d = bindTC (declareDef (vArg dd%d) (def (quote \
                ℕ) [])) (λ _ → defineFun dd%d (clause [] [] (lit (nat 4)) ∷ \
                []))\n"
               d d d);
          p (Printf.sprintf "dd%d" d) (pick2 "4" "5")
      | 8 ->
          add
            (Printf.sprintf
               "f%d : ℕ → ℕ\n\
                unquoteDef f%d = defineFun f%d (clause ((\"x\" , vArg (def \
                (quote ℕ) [])) ∷ []) (vArg (var 0) ∷ []) %s ∷ [])\n"
               d d d
               (pick2 "(var 0 [])" "(lit (string \"s\"))"));
          p (Printf.sprintf "f%d 3" d) "3"
      | 9 ->
          t ~type_:"{A : Set} → A → A"
            (Printf.sprintf "idM (λ x → %s)" (pick2 "x" "0"))
      | 10 ->
          t ~type_:"ℕ → ℕ" "lamM";
          p (td ^ " 4") (pick2 "4" "5")
      | 11 ->
          p "quoteTerm (suc zero)"
            (pick2 "con (quote suc) (vArg (con (quote zero) []) ∷ [])"
               "lit (nat 1)")
      | 12 -> p "quoteTerm 2" (pick2 "lit (nat 2)" "lit (nat 3)")
      | 13 ->
          t "idM suc 3";
          p td (pick2 "4" "3")
      | 14 -> t ~type_:(pick2 "ℕ" "Bool") "typeM"
      | 15 ->
          add
            (Printf.sprintf
               "g%d : Set → {B : Set} → B → Set\n\
                g%d = unquote (λ h → unify h (lam visible (abs \"S\" (lam \
                visible (abs \"b\" (var 1 []))))))\n"
               d d);
          p (Printf.sprintf "g%d ℕ {Bool} true" d) (pick2 "ℕ" "Bool")
      | 16 ->
          t "reduceM (2 * 3)";
          p td (pick2 "6" "5")
      | _ ->
          t
            (Printf.sprintf
               "unquote (λ h → unify h (%s (quote suc) (vArg (lit (nat 1)) ∷ \
                [])))"
               (pick2 "con" "def"));
          p td "2"
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude
    ^ "open import Agda.Builtin.Unit\n\
       open import Agda.Builtin.String\n\
       open import Agda.Builtin.Sigma\n\
       open import Agda.Builtin.Reflection\n\
       pattern vArg x = arg (arg-info visible (modality relevant quantity-ω)) x\n\
       macro\n\
      \  zeroM : Term → TC ⊤\n\
      \  zeroM h = unify h (lit (nat 0))\n\
      \  idM : Term → Term → TC ⊤\n\
      \  idM t h = unify h t\n\
      \  sucM : Term → Term → TC ⊤\n\
      \  sucM t h = unify h (con (quote suc) (vArg t ∷ []))\n\
      \  constM : ℕ → Term → TC ⊤\n\
      \  constM n h = unify h (lit (nat n))\n\
      \  failM : Term → TC ⊤\n\
      \  failM h = typeError (strErr \"no\" ∷ [])\n\
      \  catchM : Term → TC ⊤\n\
      \  catchM h = catchTC (unify h (lit (string \"s\"))) (unify h (lit (nat \
       7)))\n\
      \  normM : Term → Term → TC ⊤\n\
      \  normM t h = bindTC (normalise t) (λ v → unify h v)\n\
      \  reduceM : Term → Term → TC ⊤\n\
      \  reduceM t h = bindTC (reduce t) (λ v → unify h v)\n\
      \  lamM : Term → TC ⊤\n\
      \  lamM h = unify h (lam visible (abs \"x\" (var 0 [])))\n\
      \  typeM : Term → TC ⊤\n\
      \  typeM h = bindTC (inferType h) (λ A → bindTC (checkType (lit (nat 1)) \
       A) (λ v → unify h v))\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "Q%d" i, generate state))
  in
  match Sys.getenv_opt "AGX_REFLECTION_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_REFLECTION_SEED") in
          let count = int_of_string (Sys.getenv "AGX_REFLECTION_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases seed count))
  | None ->
      (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 1, in order:
         [A]ccepted or [R]ejected. agx agrees on every case. *)
      let agda =
        "RRRRRAARAARARAAARARARRRARRRARRRAAARRARRRRAAAAAARRRARAARRRRRARAAARRARARRRARRRAARARARRARRRRRRRRARRAAAAARRRARARAARAARRARRARAAAARAAAAAAAARARRAAARAAARAARAAARAARAAAAAAARRAAAARRRRAARAARAAAAARARAARRRRARAAAAAAAARARARRRRRRRRAAAAAAAARAARRRRARARRRARRRAARRRARAAAAARRAAAARARAAAAARRRRAARRARRRAARAAAARAAAARARRRRAAARRAARAARARARARARAAARRRRRARRARARARAAARARRRAAAAAAARAAAAAAARRARRRARRRRARARARAAAARAAAARAARARAARARAAAARRRAARRAARRARARARRAARAARRRRRRRAARRARAAARRRRRAARAARRRAAAARARARAARRRARARRARRRRARRARRAARRRARRARRRRARARRARAARAAAAAARRRRAAARAARRRRARARARRRAARARRARRAAARAARARARARRAAAAARRARAARRRRAAAAARRARAAARRRRAARRARAAARARARARAAAAAARRAAARARAAAARAAAAAARRRRRARARRRAARARARRRRRAARAARRRRRAARRARRARAARRRARRRAAARAAAAAARRRRARRRAARRAARRAARRAARAARARAARRRRRRARRAAAARARRRRAARRAAARRRARRARRRRRAAARRAAARAAAAARARRAAARAARRARRRAAAAAARAARRAAAAARARARARARAARRARARAAAARRAAARAAAAAARARARARRRRRRRAARAAAAAAAAAARARAARRRARRAARRRARAAAARRRAARRRAARRRRRARRARRRARRARRRRARAAAAARRAARAARARARRARRAAARRRRARRRARRRRARRAAAARRARRRAARRAARAAARAAAAAARRRRRRRAAAARRARRAAARAARAAAARRAARRAAARARRARRARRAAAAARARRRRRARAARARRARAAARAAARRRARRRARRRRARARRRRARRARARARRRRRRAARARARAARAAAARAAARARARRARAAAARRAAAAARRAARARRRRAAAAARARARRARRARAAARAAAARRARARRRRAAAAAARARRARRRRAAARRAARARRRAARARAARAAAARRARARRARRAARARRARARRRARRARARARRAAARRAAAAARAAARARRRARAARARARRRARAAAARRRARRAAARRAARAARRAARRRRARAARARRRAAAAAARAAARAAARRAAARRAAAARAARAAARRRARARRARAARAARAARRARARAAARAAARAAARARRRRRRAAARAAAAAARRAAAAAAARARARRRRAAAAAAARRRAAARAAAAARARRRRAAARRRRARARARAAAAAAAARRARARRARARRARRARARAAAARAAAARARRRRRRARRARARARRARRRRARAAARRAARARAARRRAAARRAAAAAARRARARAAARRARRRRRAAARAAAARRRAARRRRAARARRARRARAARARAARAAARAAAAAARAARAARARAARARAARARAARARRARARARRRAAAAAAARARAAARRARRARRRAARARRARAAARRRRARRRAARRRRRRRRARRARARARARRRRARAARARAAAARRRRRRARARRARAARRAAARRRAARARRAAAAARRRRARRRAARARRRRAAAARRAAAAAARARRARRRAAAARARRAARARAARARRRAARARAARARRAARAAAARRARRRARARARARAAAARRRRARRRARAARAAARARARARARRRRAARAAARRRRRAARRRRARAARRARRRRARRRRAARRAAAARAAARAARRRAARRARARARRARAAAARAAAAAARARRRRAAAARAAAARRAAARARAARAARRARRARRAAAAARAAAAAAAARARRRAARARRARRARAARRRAAARAAAARAARRRARARAAAAARARAARAARAAAARARAARAAAAAAARRARARRRRRARAARRARARAAARAAARARRRARAAARRARRRRRARRRRAARRARAAAAARRRAAARRRAARAAAARAARAAAAARRRAAARARAAAAAAAAARAAAAAAAARRARAAAAAARRRARRARRAARRAAARRARARRAARAARAARAARARRRRRRRRRAAAAARAAAAAAAAARAARAAARARARRAARAAARRRRARRRAAAAAAARRAARRRARAARRAARAARAAARAAARARRRARRRARRARRRAARRRAARARAARRRRRARRAARAARAAAAARARARAAARAAARARRAAARAARAAAAARAAARAARRAAAARRARRRAAAAARAARARAAARARAAARAARRAARRARRRRAARRAARAARRARARRAAARAARRAAAARRARARRAAAARRRAARRRARRRAAARAARRARRRRRAARRARARAARRAAARRRARRRRAAAAAAARRRRRRRRRAAAAARARARARRARRARARARRARAARARAAAARARAARAAAARARAARARAAAAARRRARARRRRARRRAARAAAARRAAAARAAAARARRAAAAARAARARARRRRRARAARAAARARARRRARRARRRARRRAAARAAAARRAARAAARRAARRRRRRRARRAAARRRAARAAAAARAARRARRRRRRAAAARRARARAAARARARRRARARRRRARAAAARAARAAAARRAARAAARAAARARARRARRARAAAAARRRARARARAAAARRRRAAAARRRAARRRAAARAARRAARARRAAAARRRRARARAARAAAARAAARARRRARRRAAAARARRARAARAARARAAAARARRRRRARARRAARAAARARRRRAARRRARARRRRAAARARARARRAARRAAARRARAARRRAARRAARAAAARRRAARAAARRAARAARRRARRARAAAARRAARRARARAR"
      in
      it "should run generated macros and unquoting as pinned Agda does"
        (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"a1968e58cc1c3c42bd5fb18a8c3473ee"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "Q%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
