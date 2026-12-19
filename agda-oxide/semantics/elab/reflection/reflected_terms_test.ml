let accepts, rejects = Source_cases.(accepts, rejects)
let header, run = Metaprograms_sources_test.(header, run)

let register it =
  it "should learn the shared endpoint before checking a mapped proof"
    (fun () ->
      let source target =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

inspect : Term → Term → TC ⊤
inspect (def (quote _≡_) _) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
infix 5 _map_
infixr 4 _then_
_map_ : (f : Nat → Nat) → {x y : Nat} → x ≡ y → f x ≡ f y
f map refl = refl
_then_ : ∀ {x y z : Nat} → x ≡ y → y ≡ z → x ≡ z
refl then q = q
test : ∀ n → suc n ≡ suc %s
test n = suc map probe then refl
|}
          target
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "(suc n)") "!=");
  it "should infer both indices before running a delayed transport proof"
    (fun () ->
      let source parameters target =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

inspect : Term → Term → TC ⊤
inspect (def (quote _≡_) _) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
transport : %s → x ≡ y → P x → P y
transport P refl p = p
NonZero : Nat → Set
NonZero zero = Nat
NonZero (suc n) = ⊤
test : ∀ n → NonZero n → NonZero %s
test n nz = transport NonZero probe nz
|}
          parameters target
      in
      List.iter
        (fun parameters ->
          accepts ~bare:true (source parameters "n");
          rejects ~bare:true (source parameters "(n + n)") "!=")
        [
          "(P : Nat → Set) {x y : Nat}";
          "∀ {a b} {A : Set a} (P : A → Set b) {x y : A}";
        ]);
  it "should recover a projected result after refining its index" (fun () ->
      let source head spine =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

record Order : Set₁ where
  field rel : Nat → Nat → Set
open Order {{...}} using (rel)
instance
  order : Order
  order = record { rel = _≡_ }
data Less (a b : Nat) : Set where
  diff : (k : Nat) → b ≡ suc k + a → Less a b
inspect : Term → Term → TC ⊤
inspect (def (quote %s) %s) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
test : ∀ {a b} → Less a b → rel b b
test (diff k refl) = probe
|}
          head spine
      in
      accepts ~bare:true (source "Order.rel" "_");
      rejects ~bare:true (source "_≡_" "_") "wrong head";
      rejects ~bare:true (source "Order.rel" "(_ ∷ _)") "withheld reflection");
  it "should expose the checked datatype head of a constructor field" (fun () ->
      let source head spine value =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

data Box (n : Nat) : Set where
  pack : (m : Nat) → n ≡ m → Box n

inspect : Term → Term → TC ⊤
inspect (def (quote %s) %s) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)

test : ∀ n → Box n
test n = pack %s probe
|}
          head spine value
      in
      accepts ~bare:true (source "_≡_" "_" "n");
      rejects ~bare:true (source "Nat" "_" "n") "wrong head";
      rejects ~bare:true (source "_≡_" "_" "(suc n)") "!=";
      rejects ~bare:true (source "_≡_" "(_ ∷ _)" "n") "withheld reflection");
  it "should give a parenthesized macro the applied function domain" (fun () ->
      let source =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

inspect : Term → Term → TC ⊤
inspect (def (quote _≡_) _) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)

supply : (n : Nat) → n ≡ n → Nat
supply n p = n
test : Nat
test = supply zero (probe)
ok : test ≡ zero
ok = refl
|}
      in
      let infix rhs =
        source
        ^ {|
macro
  applied : Term → Term → TC ⊤
  applied t h = bindTC (inferType h) (λ ty → inspect ty h)
infixr -20 _$_
_$_ : ∀ {a b} {A : Set a} {B : A → Set b} → (∀ x → B x) → ∀ x → B x
f $ x = f x
erase : ∀ {x y : Nat} → x ≡ y → x ≡ y
erase p = p
goal : zero ≡ |}
        ^ rhs ^ "\ngoal = erase $ applied zero\n"
      in
      accepts ~bare:true (infix "zero");
      rejects ~bare:true (infix "suc zero") "!=";
      rejects ~bare:true (source ^ "bad : test ≡ suc zero\nbad = refl\n") "!=");
  it "should recover a local proof domain in a reordered with telescope"
    (fun () ->
      let source head =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

inspect : Term → Term → TC ⊤
inspect (def (quote %s) _) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
test : (n : Nat) → (n ≡ n → Nat) → Nat
test n f with n
... | zero = f probe
... | suc k = f probe
|}
          head
      in
      accepts ~bare:true (source "_≡_");
      rejects ~bare:true (source "Nat") "wrong head");
  it "should expose a stable goal head across index refinement" (fun () ->
      let source name spine rhs =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection
data Less (n m : Nat) : Set where
  diff : ∀ k (eq : m ≡ suc k + n) → Less n m
inspect : Term → Term → TC ⊤
inspect (def (quote %s) %s) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
proof : ∀ {n m} → Less n m → m ≡ %s
proof (diff k refl) = probe

|}
          name spine rhs
      in
      accepts ~bare:true (source "_≡_" "_" "m");
      rejects ~bare:true (source "Nat" "_" "m") "wrong head";
      rejects ~bare:true (source "_≡_" "_" "suc m") "!=";
      rejects ~bare:true (source "_≡_" "(_ ∷ _)" "m") "withheld reflection");
  it
    "should distinguish a split zero from a literal in a reflected clause \
     target" (fun () ->
      let source zero proof =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection
pattern v x = arg (arg-info visible (modality relevant quantity-ω)) x
inspect : Term → Term → TC ⊤
inspect (def (quote _≡_) (_ ∷ _ ∷ v (def (quote _+_) (v (%s) ∷ v (var 0 []) ∷ [])) ∷ _ ∷ [])) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "unexpected target" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
%s
|}
          zero proof
      in
      let constructor = "con (quote zero) []" and literal = "lit (nat 0)" in
      let split =
        "proof : (a n : Nat) → a + n ≡ a + n\n\
         proof zero n = probe\n\
         proof (suc a) n = refl"
      in
      let direct rhs =
        "proof : (n : Nat) → 0 + n ≡ " ^ rhs ^ "\nproof n = probe"
      in
      accepts ~bare:true (source constructor split);
      accepts ~bare:true (source literal (direct "n"));
      rejects ~bare:true (source literal split) "unexpected target";
      rejects ~bare:true (source constructor (direct "n")) "unexpected target";
      rejects ~bare:true (source literal (direct "suc n")) "!=");
  it "should run a re-exported macro with its module argument" (fun () ->
      let source action expected =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
open import Agda.Builtin.Unit
open import Agda.Builtin.List
module Params (n : Nat) where
  macro
    solve : Term → TC ⊤
    solve h = %s
module Use where
  open Params 3 public
open Use
test : Nat
test = solve
ok : test ≡ %d
ok = refl

|}
          action expected
      in
      let solve = "unify h (lit (nat n))" in
      accepts ~bare:true (source solve 3);
      rejects ~bare:true (source solve 4) "!=";
      rejects ~bare:true
        (source "typeError (strErr \"rejected goal\" ∷ [])" 3)
        "rejected goal");
  it "should resolve a tactic instance before a reflected absurd split"
    (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection

record Key (A : Set) : Set where
  field read : A → Nat
open Key {{...}}
instance
  kb : Key Bool
  kb .read _ = 0
  key : Key Nat
  key .read x = %s
twice : Nat → Nat
twice zero = zero
twice (suc n) = suc (suc (twice n))
use : {A : Set} {{_ : Key A}} (x : A) → (twice (read x) ≡ 0 → Nat) → Nat
use x f = 7

pattern vArg x = arg (arg-info visible (modality relevant quantity-ω)) x
macro
  probe : Term → TC ⊤
  probe h = unify h (def (quote use)
    (vArg (var 0 []) ∷ vArg (pat-lam (absurd-clause [] (vArg (absurd 0) ∷ []) ∷ []) []) ∷ []))
test : Nat → Nat
test n = probe
|}
          result
      in
      accepts ~bare:true (source "suc x");
      rejects ~bare:true (source "0") "constructor refl applies");
  it "should infer the level of a reflected function with an unknown codomain"
    (fun () ->
      let source domain =
        header
        ^ {|
n : ℕ
n = unquote (λ h → bindTC (quoteTC (ℕ → ℕ)) λ t →
  bindTC (unify t (pi (vArg (def (quote |}
        ^ domain
        ^ {|) [])) (abs "x" unknown))) λ _ →
  unify h (lit (nat 3)))
test : n ≡ 3
test = refl
|}
      in
      accepts (source "ℕ");
      rejects (source "Bool") "!=");
  it "should keep a dependent reflected level in the infinite universe"
    (fun () ->
      let source sort =
        header ^ {|
open import Agda.Primitive using (Level; Setω)
family : |}
        ^ sort
        ^ {|
family = unquote (λ h → unify h (pi (vArg (def (quote Level) []))
  (abs "i" (agda-sort (set (var 0 []))))))
|}
      in
      accepts (source "Setω");
      rejects (source "Set₁") "Setω");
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
  it "should check the extent of a reflected transport" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source face =
        header
        ^ "open import Agda.Primitive.Cubical\n\
           f : (A : I → Set) → A i0 → A i1\n\
           f A x = unquote (λ h → unify h (def (quote primTransp)\n\
          \  (vArg (var 1 []) ∷ vArg (quoteTerm " ^ face
        ^ ") ∷ vArg (var 0 []) ∷ [])))\n"
      in
      accepts ~options (source "i0");
      rejects ~options (source "i1") "A i != A i0");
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
          x : (A : I → Set) → I → A i0 → A i1\n\
          x = unquote (λ h → unify h (def (quote primTransp) []))\n")
        "must be fully applied";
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
        "lit (nat 2)")
(* Agda 2.8.0 accepts the same file, warning that the tactic of
     [explicit] is ignored. *)
