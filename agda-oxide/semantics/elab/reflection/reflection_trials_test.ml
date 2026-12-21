let accepts, rejects = Source_cases.(accepts, rejects)

let reversal =
  {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Reflection
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.List
open import Agda.Builtin.Unit
record Sym (R : Bool → Bool → Set) : Set where
  field reverse : ∀ {x y} → R x y → R y x
open Sym ⦃ ... ⦄
instance
  paths : Sym _≡_
  paths = record { reverse = rev } where
    postulate rev : ∀ {x y : Bool} → x ≡ y → y ≡ x
  other : Sym (λ _ _ → Bool)
  other = record { reverse = λ b → b }
|}

let register it =
  it "should expose only the telescope shape of a discarded constructor type"
    (fun () ->
      let query = "withNormalisation true (inferType (con (quote pair) []))" in
      let action ?(before = "") ?(commit = "false") query =
        Printf.sprintf "bindTC (%s) λ t → %sreturnTC (t , %s)" query before
          commit
      in
      let source ?(field = "_") ?(read = "") ?(count = 2) computation =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
record Pair (A B : Set) : Set where
  constructor pair
  field fst : A
        snd : B
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (runSpeculative
    (%s)) λ where
       (pi %s (abs _ (pi _ _))) → %sunify h (lit (nat %d))
       _ → typeError []
module _ (A B : Set) where
  count : Pair A B → Nat
  count x = inspect
  law : (x : Pair A B) → count x ≡ 2
  law _ = refl
|}
          computation field read count
      in
      let pending = "runSpeculative with pending obligations" in
      let opaque = "a metaprogram that inspects a withheld reflection" in
      let normal = action query in
      accepts ~bare:true (source normal);
      rejects ~bare:true (source ~count:3 normal) "3 ≡ 3 !=< 3 ≡ 2";
      rejects ~bare:true (source (action ~commit:"true" query)) pending;
      rejects ~bare:true
        (source
           (action ~before:"bindTC (checkType unknown unknown) λ _ → " query))
        pending;
      rejects ~bare:true
        (source (action ("runSpeculative (" ^ normal ^ ")")))
        pending;
      rejects ~bare:true (source ~field:"(arg _ (meta _ _))" normal) opaque;
      rejects ~bare:true
        (source ~field:"(arg _ x)" ~read:"bindTC (inferType x) λ _ → " normal)
        opaque);
  it "should keep section variables fixed in a compatibility test" (fun () ->
      let source commit =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
module Outer (A : Set) (B : Set) where
  data F : Nat → Set where
    here : ∀ {n} → F (suc n)
  vis : Term → Arg Term
  vis = arg (arg-info visible (modality relevant quantity-ω))
  index : Term → Term
  index t = def (quote F) (vis t ∷ [])
  left right : Term
  left = index unknown
  right = left
  answer : Bool
  answer = unquote λ h → bindTC (runSpeculative
      (catchTC (bindTC (unify left right) λ _ → returnTC (true , %s))
               (returnTC (false , false)))) λ where
      true → unify h (con (quote true) [])
      false → unify h (con (quote false) [])
  law : answer ≡ true
  law = refl
|}
          commit
      in
      accepts ~bare:true (source "false");
      rejects ~bare:true (source "true")
        "runSpeculative with pending obligations");
  it "should roll back a shared index only after successful unification"
    (fun () ->
      let source ?(after = "") right operands commit result =
        Printf.sprintf
          {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data F : Nat → Set where
  here : ∀ {n} → F (suc n)
vis : Term → Arg Term
vis = arg (arg-info visible (modality relevant quantity-ω))
index : Term → Term
index t = def (quote F) (vis t ∷ [])
left right : Term
left = index (con (quote suc) (vis unknown ∷ []))
right = %s
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (runSpeculative
    (catchTC (bindTC (unify %s) λ _ → %sreturnTC (true , %s))
             (returnTC (false , false)))) λ where
    true → unify h (con (quote true) [])
    false → unify h (con (quote false) [])
answer : Bool
answer = inspect
law : answer ≡ %s
law = refl
|}
          right operands after commit result
      in
      let same = source "left" "left right" in
      let pending = "runSpeculative with pending obligations" in
      accepts ~bare:true (same "false" "true");
      accepts ~bare:true
        (source "index (lit (nat 0))" "left right" "false" "false");
      accepts ~bare:true
        (source "index unknown" "(index unknown) right" "false" "true");
      rejects ~bare:true (same "false" "false") "true ≡ true !=< true ≡ false";
      rejects ~bare:true (same "true" "true") pending;
      rejects ~bare:true
        (source "left" "unknown unknown" "false" "true")
        pending;
      rejects ~bare:true
        (source ~after:"bindTC (checkType unknown (quoteTerm Nat)) λ _ → "
           "left" "left right" "false" "true")
        pending);
  it "should compare constructor indices against fresh variables under a binder"
    (fun () ->
      accepts ~bare:true
        {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data Wrap : Set where
  mk : Nat → Wrap
data F : Wrap → Bool → Set where
  here : ∀ {n} → F (mk n) true
vis : Term → Arg Term
vis = arg (arg-info visible (modality relevant quantity-ω))
index : Term → Term → Term
index t b = def (quote F) (vis t ∷ vis b ∷ [])
left right : Term
left = index (con (quote mk) (vis unknown ∷ [])) unknown
right = index unknown unknown
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (inContext (("n" , vis (quoteTerm Nat)) ∷ []) (runSpeculative
    (catchTC (bindTC (unify left right) λ _ → returnTC (true , false))
             (returnTC (false , false))))) λ where
    true → unify h (con (quote true) [])
    false → unify h (con (quote false) [])
answer : Bool
answer = inspect
law : answer ≡ true
law = refl
|});
  it "should publish a direct declaration only in the successful alternative"
    (fun () ->
      let source first fallback declaration expected =
        Metaprograms_sources_test.generating
        ^ Printf.sprintf
            {|
setup : Name → TC ⊤
setup n = bindTC (catchTC (declareDef (vArg n) %s) (%s)) λ _ →
  defineFun n (clause [] [] (lit (nat 1)) ∷ [])
%s answer = setup answer
ok : answer ≡ %d
ok = refl
|}
            first fallback declaration expected
      in
      let fresh = "unquoteDecl" and known = "answer : ℕ\nunquoteDef" in
      accepts (source "natT" "typeError []" fresh 1);
      accepts (source "natT" "returnTC tt" known 1);
      accepts (source "(lit (nat 1))" "declareDef (vArg n) natT" fresh 1);
      rejects
        (source "(lit (nat 1))" "returnTC tt" fresh 1)
        "Missing declaration for answer";
      rejects (source "natT" "typeError []" fresh 2) "!=<");
  it
    "should replay a relation operand only when its tactic blocks on that \
     relation" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source on_meta =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
data Either (A B : Set) : Set where
  right : B → Either A B
record Apply (F A : Set) (B : A → Set) : Set₁ where
  infixr 0 _$_
  field _$_ : F → (x : A) → B x
open Apply ⦃ ... ⦄
instance
  fun : ∀ {A : Set} {B : A → Set} → Apply ((x : A) → B x) A B
  fun ._$_ f x = f x
record Comp (P Q R : Bool → Bool → Set) : Set where
  infixr 30 _∙_
  field _∙_ : ∀ {x y z} → P x y → Q y z → R x z
open Comp ⦃ ... ⦄
postulate join : Comp _≡_ _≡_ _≡_
instance
  paths : Comp _≡_ _≡_ _≡_
  paths = join
Dummy : Bool → Bool → Set
Dummy _ _ = Bool
postulate both : Comp Dummy Dummy Dummy
instance
  bools : Comp Dummy Dummy Dummy
  bools = both
done : (x : Bool) → x ≡ x
done x i = x
macro
  inspect : Term → TC ⊤
  inspect h = withNormalisation true (bindTC (inferType h) λ where
    (def _ (_ ∷ _ ∷ arg _ (con _ _) ∷ _ ∷ [])) → bindTC (quoteTC (done true)) (unify h)
    (meta m _) → |}
        ^ on_meta
        ^ {|
    _ → typeError (strErr "missing endpoint" ∷ []))
goal : Either Bool (true ≡ true)
goal = right $ inspect ∙ done true
|}
      in
      accepts ~options ~bare:true (source "blockOnMeta m");
      rejects ~options ~bare:true
        (source {|typeError (strErr "open relation" ∷ [])|})
        "a metaprogram that inspects a withheld reflection");
  it "should check both endpoints through an overloaded application wrapper"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source endpoint pattern =
        reversal
        ^ {|
open import Agda.Builtin.Sigma
Π : Bool → (A : Set) → (A → Set) → Set
Π true A B = (x : A) → B x
Π false A B = Bool
record App (F A : Set) (B : Σ F (λ _ → A) → Set) : Set where
  field run : (f : F) → Π true A (λ x → B (f , x))
open App ⦃ ... ⦄
instance
  apply : ∀ {A B : Set} → App (A → B) A (λ _ → B)
  apply .run f x = f x
  special : App (Bool → Bool) Bool (λ _ → Bool)
  special .run f x = f x
mark : Bool → Bool
mark x = x
{-# NOINLINE mark #-}
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (inferType h) λ where
    (def _ (_ ∷ _ ∷ arg _ (|}
        ^ pattern
        ^ {|) ∷ _ ∷ [])) →
      unify h (lam visible (abs "i" (con (quote true) [])))
    (meta m _) → blockOnMeta m
    _ → typeError (strErr "lost endpoint" ∷ [])
goal : |}
        ^ endpoint ^ {| ≡ mark true
goal = run reverse inspect
|}
      in
      let written = "def (quote mark) _" in
      accepts ~bare:true ~options (source "true" written);
      rejects ~bare:true ~options (source "false" written) "true != false";
      rejects ~bare:true ~options
        (source "true" "con (quote true) _")
        "lost endpoint");
  it "should use the result path to check a reflected reversal argument"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source endpoint =
        reversal
        ^ {|
macro
  inspect : Term → TC ⊤
  inspect h = unify h (def (quote reverse)
    (arg (arg-info visible (modality relevant quantity-ω))
         (lam visible (abs "i" (con (quote true) []))) ∷ []))
goal : true ≡ |}
        ^ endpoint ^ {|
goal = inspect
|}
      in
      accepts ~bare:true ~options (source "true");
      rejects ~bare:true ~options (source "false") "true != false");
  it "should roll back a fresh argument only after its domain was solved"
    (fun () ->
      let source argument commit result =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
id : Nat → Nat
id n = n
call : Term → Term
call x = def (quote id) (arg (arg-info visible (modality relevant quantity-ω)) x ∷ [])
macro
  probe : Term → TC ⊤
  probe h =
    bindTC (runSpeculative
      (bindTC (checkType unknown unknown) λ x →
       bindTC (checkType (call x) (quoteTerm Nat)) λ _ →
       bindTC (withReconstructed true
         (checkType (con (quote true) []) (quoteTerm Bool))) λ where
       (con (quote true) []) → returnTC (%s , %s)
       _ → typeError []))
      (λ n → unify h (lit (nat %s)))
test : Nat
test = probe
law : test ≡ 7
law = refl
|}
          argument commit result
      in
      accepts ~bare:true (source "7" "false" "n");
      rejects ~bare:true (source "7" "true" "n")
        "runSpeculative with pending obligations";
      rejects ~bare:true (source "x" "false" "7")
        "a metavariable escaping runSpeculative");
  it "should discard unused local domains only when the trial rolls back"
    (fun () ->
      let source action =
        {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
v : Arg Term
v = arg (arg-info visible (modality relevant quantity-ω)) unknown
answer : Nat
answer = unquote λ h → bindTC (runSpeculative
  (extendContext "i" v (|}
        ^ action ^ {|))) (λ n → unify h (lit (nat n)))
|}
      in
      accepts ~bare:true (source "returnTC (4 , false)");
      accepts ~bare:true (source {|extendContext "j" v (returnTC (4 , false))|});
      rejects ~bare:true
        (source "returnTC (4 , true)")
        "runSpeculative with pending obligations";
      rejects ~bare:true
        (source "bindTC (checkType unknown unknown) λ _ → returnTC (4 , false)")
        "runSpeculative with pending obligations");
  it "should keep the local spine of an inferred type in a reversible trial"
    (fun () ->
      let source trial result solve =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
macro
  fetch : Term → TC ⊤
  fetch h =
    bindTC (runSpeculative
      (bindTC (inferType unknown) λ where
        t@(meta m (arg _ (var 0 []) ∷ [])) →
          bindTC (runSpeculative (bindTC (unify %s (def (quote Bool) [])) λ _ →
            returnTC (7 , false))) λ n → returnTC (%s)
        _ → typeError (strErr "wrong type spine" ∷ [])))
      (λ n → unify h (lit (nat %s)))
test : Bool → Nat
test b = fetch
law : test true ≡ 7
law = refl
|}
          trial result solve
      in
      accepts ~bare:true (source "t" "n , false" "n");
      rejects ~bare:true
        (source "t" "n , true" "n")
        "runSpeculative with pending obligations";
      rejects ~bare:true
        (source "t" "t , false" "7")
        "a metavariable escaping runSpeculative";
      rejects ~bare:true
        (source "(meta m [])" "n , false" "n")
        "unquoting a metavariable other than the hole of the tactic");
  it "should preserve a product when reducing a reflected clause goal"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source result =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.List
mark : Bool → Bool
mark b = b
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (inferType h) λ t → bindTC (reduce t) λ where
    (pi (arg _ (def (quote Bool) [])) (abs _ (def (quote Bool) []))) →
      unify h (def (quote mark) [])
    _ → typeError (strErr "wrong product" ∷ [])
test : Bool → |}
        ^ result ^ "\ntest = inspect\n"
      in
      accepts ~bare:true ~options (source "Bool");
      rejects ~bare:true ~options (source "⊤") "wrong product");
  it "should preserve an endpoint definition when reducing a path goal"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source endpoint =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Reflection
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.List
open import Agda.Builtin.Unit
mark : Bool → Bool
mark b = b
{-# NOINLINE mark #-}
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (inferType h) λ t → bindTC (reduce t) λ where
    (def (quote PathP) (_ ∷ _ ∷ arg _ (def (quote mark) _) ∷ _ ∷ [])) →
      unify h (lam visible (abs "i" (con (quote true) [])))
    _ → typeError []
goal : mark true ≡ |}
        ^ endpoint ^ {|
goal = inspect
|}
      in
      accepts ~bare:true ~options (source "true");
      rejects ~bare:true ~options (source "false") "true != false");
  it "should expose the path goal under an unchanged module telescope"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source goal =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Reflection
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.List
open import Agda.Builtin.Unit
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (inferType h) λ where
    (def _ (_ ∷ _ ∷ arg _ x ∷ _ ∷ [])) →
      unify h (lam visible (abs "i" (var 1 [])))
    _ → typeError []
module _ (x : Bool) where
|}
        ^ goal ^ "\n"
      in
      accepts ~bare:true ~options (source "  proof : x ≡ x\n  proof = inspect");
      accepts ~bare:true ~options
        (source "  proof : (y : Bool) → y ≡ y\n  proof y = inspect");
      rejects ~bare:true ~options
        (source "  proof : (y : Bool) → x ≡ y\n  proof y = inspect")
        "y != x")
