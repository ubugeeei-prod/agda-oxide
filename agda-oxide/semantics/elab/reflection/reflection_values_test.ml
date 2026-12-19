let accepts, rejects = Source_cases.(accepts, rejects)
let header = Metaprograms_sources_test.header

let register it =
  it "should check both endpoints of a reflected path lambda" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source left right =
        header ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≈_)\n"
        ^ "p : " ^ left ^ " ≈ " ^ right ^ "\n"
        ^ {|p = unquote λ h → unify h (lam visible (abs "i" (con (quote true) [])))|}
      in
      accepts ~options (source "true" "true");
      rejects ~options (source "false" "true") "true != false";
      rejects ~options (source "true" "false") "true != false");
  it "should reduce a projection on a variable without changing its index"
    (fun () ->
      let source index =
        {|
module test where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
record Box (n : Nat) : Set₁ where
  field carrier : Set
macro
  inspect : Set → Term → TC ⊤
  inspect A h = bindTC (quoteTC A) λ t → bindTC (reduce t) λ where
    (def (quote Box.carrier) (_ ∷ arg _ (var |}
        ^ index
        ^ {| []) ∷ [])) → unify h (lit (nat 7))
    _ → typeError (strErr "unexpected projection" ∷ [])
test : (n : Nat) → Box n → Nat
test n b = inspect (Box.carrier b)
|}
      in
      accepts ~bare:true (source "0");
      rejects ~bare:true (source "1") "unexpected projection");
  it "should run a chosen instance's tactic with its inferred index" (fun () ->
      let source =
        {|
module test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
choose : Nat → Term → TC ⊤
choose n h = bindTC (quoteTC n) (unify h)
record Given (n : Nat) : Set where
  constructor given
  field val : Nat
instance
  pick : {n : Nat} → {@(tactic choose n) k : Nat} → Given n
  pick {k = k} = given k
read : (n : Nat) → {{Given n}} → Nat
read n {{g}} = Given.val g
value : Nat
value = read 5
|}
      in
      accepts ~bare:true (source ^ "law : read 5 ≡ 5\nlaw = refl\n");
      rejects ~bare:true (source ^ "bad : read 5 ≡ 6\nbad = refl\n") "!=<");
  it "should retry a normalized goal only when the tactic blocks on it"
    (fun () ->
      let source block right =
        {|
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit
open import Agda.Builtin.Reflection
macro
  prove : Term → TC ⊤
  prove h = withNormalisation true (bindTC (inferType h) λ where
    (def (quote _≡_) _) → unify h (con (quote refl) [])
|}
        ^ block
        ^ {|
    _ → typeError (strErr "wrong goal" ∷ []))
infixr 0 bind
syntax bind e (λ x → b) = let[ x := e ] b
bind : ∀ {A B : Set} → A → (A → B) → B
bind x f = f x
ok : zero ≡ |}
        ^ right ^ {|
ok = let[ _ := zero ] let[ _ := zero ] prove
|}
      in
      let wait = "    (meta m _) → blockOnMeta m" in
      accepts ~bare:true (source wait "zero");
      rejects ~bare:true (source wait "suc zero") "!=";
      rejects ~bare:true (source "" "zero") "withheld reflection");
  it "should number refined hypotheses after their dependencies" (fun () ->
      let source index =
        {|
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (withNormalisation true getContext) λ where
    (("q" , _) ∷ ("z" , _) ∷ ("p" , _) ∷ ("m" , _) ∷ ("k" , _) ∷ []) → unify h (var |}
        ^ index
        ^ {| [])
    _ → typeError (strErr "wrong head" ∷ [])
postulate substCase : ∀ {n m : Nat} → n ≡ m → (n ≡ m → Nat) → Nat
sample : (n : Nat) → n ≡ n → (k m z : Nat) → suc m ≡ n → Nat
sample n p k m z q = substCase q λ where refl → inspect
|}
      in
      accepts ~bare:true (source "3");
      rejects ~bare:true (source "2") "!=< Nat");
  it "should normalize context domains before their own binders" (fun () ->
      let source mode pattern signature =
        {|
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Reflection
Alias : Set
Alias = Nat
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (withNormalisation |}
        ^ mode ^ {| getContext) λ where
    |} ^ pattern
        ^ {| → unify h (lit (nat 1))
    _ → typeError (strErr "wrong head" ∷ [])
sample : |}
        ^ signature ^ " = inspect\n"
      in
      let alias flag name =
        source flag
          ("((_ , arg _ (def (quote " ^ name ^ ") [])) ∷ [])")
          "Alias → Nat\nsample n"
      in
      let dependent i =
        source "true"
          ("((_ , arg _ (var " ^ i ^ " [])) ∷ _ ∷ [])")
          "(A : Set) → A → Nat\nsample A n"
      in
      accepts ~bare:true (alias "true" "Nat");
      rejects ~bare:true (alias "true" "Alias") "wrong head";
      rejects ~bare:true (alias "false" "Nat") "withheld reflection";
      accepts ~bare:true (dependent "0");
      rejects ~bare:true (dependent "1") "wrong head");
  it "should expose a later record field goal to a constructor tactic"
    (fun () ->
      let source lhs =
        {|
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit
open import Agda.Builtin.Reflection
record Proof (n : Nat) : Set where
  constructor build
  field
    lhs : Nat
    rhs : Nat
    proof : lhs ≡ n
macro
  solve : Term → TC ⊤
  solve h = bindTC (inferType h) λ where
    (def (quote _≡_) _) → unify h (con (quote refl) [])
    _ → typeError (strErr "wrong head" ∷ [])
ok : Proof zero
ok = build |}
        ^ lhs ^ " zero solve\n"
      in
      accepts ~bare:true (source "zero");
      rejects ~bare:true (source "1") "!=");
  it "should keep the function name and argument count under a module parameter"
    (fun () ->
      let source args =
        {|
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit
open import Agda.Builtin.Reflection

data At (n : Nat) : Set where
  at : At n
postulate two : At 2
module _ (k : Nat) where
  f : {n : Nat} → At n → Nat
  f {n} _ = n
  macro
    inspect : Nat → Term → TC ⊤
    inspect x hole = bindTC (quoteTC x) λ where
      (def (quote f) |}
        ^ args
        ^ {|) → unify hole (lit (nat 2))
      _ → typeError (strErr "bad arity" ∷ [])
  got : Nat
  got = inspect (f two)
  ok : got ≡ 2
  ok = refl
|}
      in
      accepts ~bare:true (source "(_ ∷ _ ∷ [])");
      rejects ~bare:true (source "(_ ∷ [])") "bad arity";
      rejects ~bare:true (source "(_ ∷ _ ∷ _ ∷ [])") "bad arity");
  it "should preserve an excluded function at the head of a reflected goal"
    (fun () ->
      let source names =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
F : Set → Set
F X = X
inspect : Term → Term → TC ⊤
inspect (def (quote F) (arg _ (def (quote Nat) []) ∷ [])) h = unify h (lit (nat 1))
inspect _ _ = typeError (strErr "wrong head" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , %s)
    (bindTC (inferType h) λ t → bindTC (reduce t) λ u → inspect u h)
answer : F Nat
answer = solve
|}
          names
      in
      accepts ~bare:true (source "quote F ∷ []");
      rejects ~bare:true (source "[]") "wrong head");
  it "should preserve a restricted head over module parameters" (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
F : Set → Set
F X = X
inspect : Term → Term → TC ⊤
inspect (def (quote F) (arg _ (var 1 []) ∷ [])) h = unify h (var 0 [])
inspect _ _ = typeError (strErr "wrong head" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote F ∷ [])
    (bindTC (inferType h) λ t → bindTC (reduce t) λ u → inspect u h)
module _ {A : Set} (a : A) where
  answer : F A
  answer = solve
|});
  it "should reject restricted conversion of two closed terms" (fun () ->
      rejects ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
one : Nat
one = 1
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote one ∷ [])
    (bindTC (unify (def (quote one) []) (lit (nat 1))) λ _ → unify h (lit (nat 1)))
answer : Nat
answer = solve
|}
        "restricted definition reduction outside a fresh goal");
  it "should preserve quantity in reflected types and use the callee's quantity"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let source body =
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Unit

er : ArgInfo
er = arg-info visible (modality relevant quantity-0)
ty : Term
ty = pi (arg er (quoteTerm Nat)) (abs "x" (quoteTerm Nat))

T : Set
T = unquote λ h → unify h ty
f : T
f n = |}
        ^ body ^ "\n"
      in
      let application domain =
        source "zero"
        ^ Printf.sprintf
            {|
keep : %s → Nat
keep n = zero
apply : (@0 n : Nat) → Nat
apply n = unquote λ h → unify h (def (quote keep) (arg er (var 0 []) ∷ []))
|}
            domain
      in
      accepts ~options ~bare:true (application "(@0 k : Nat)");
      rejects ~options ~bare:true (source "n") "VariableIsErased";
      rejects ~options ~bare:true (application "Nat") "VariableIsErased");
  it "should preserve a projection in the domain of a transparent arrow"
    (fun () ->
      let source name =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)
record Order (A : Set) : Set₁ where
  field rel : A → A → Set
open Order {{...}}
instance
  ord : Order Nat
  ord .rel a b = a ≡ b
inspect : Term → Term → TC ⊤
inspect (def (quote %s) _) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
Wrapper : Set → Set
Wrapper A = A → ⊤
consume : (n : Nat) → Wrapper (rel n n)
consume n eq = tt
test : Nat → ⊤
test n = consume n probe
|}
          name
      in
      accepts ~bare:true (source "Order.rel");
      rejects ~bare:true (source "_≡_") "wrong head");
  it "should normalize an inferred type without exposing a numeric argument"
    (fun () ->
      let source operation result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit using (⊤)
postulate
  At : Nat → Set
  use : {n : Nat} → At n → At (suc zero)
  p : At 0
macro
  see : Term → Term → TC ⊤
  see t h = bindTC (%s) λ a → bindTC (quoteTC a) (unify h)
pattern v x = arg (arg-info visible (modality relevant quantity-ω)) x
test : see (use p) ≡ def (quote At) (v (%s) ∷ [])
test = refl
|}
          operation result
      in
      let normalized = "withNormalisation true (inferType t)" in
      accepts ~bare:true (source normalized "lit (nat 1)");
      rejects ~bare:true (source normalized "lit (nat 2)") "!=<";
      rejects ~bare:true
        (source "returnTC t" "lit (nat 1)")
        "quoteTC of a value that holds a withheld term");
  it "should reflect an operand's field alias at the original variable index"
    (fun () ->
      let source index =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc; zero; _+_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection
data Less (n m : Nat) : Set where
  diff : ∀ k → m ≡ suc (k + n) → Less n m
pattern v x = arg (arg-info visible (modality relevant quantity-ω)) x
inspect : Term → Term → TC ⊤
inspect (def (quote _≡_) (_ ∷ _ ∷ v (var %d []) ∷ _ ∷ [])) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong index" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
take : (n : Nat) → n ≡ n → Nat
take n _ = n
test : ∀ {n} → Less n 1 → Nat
test {zero} _ = 0
test {suc n} (diff k eq) = take k probe
|}
          index
      in
      accepts ~bare:true (source 1);
      rejects ~bare:true (source 0) "wrong index");
  it "should inspect the goal of a pattern lambda with a captured parameter"
    (fun () ->
      let source target =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc)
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
test : (n : Nat) → n ≡ n → n ≡ %s
test n = λ where refl → probe
|}
          target
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "suc n") "n ≡ n !=< n ≡ suc n");
  it "should retain a pending projection only if it discards withheld syntax"
    (fun () ->
      let source definition =
        Printf.sprintf
          {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
record R (A : Set) : Set where
  field f : (Nat → Nat) → A
instance
  natR : R Nat
  R.f natR g = g 2
%s
macro
  probe : {A : Set} → ⦃ r : R A ⦄ → Term → TC ⊤
  probe ⦃ r ⦄ h = bindTC (inferType (lit (nat 1))) λ t →
    bindTC (quoteTC (R.f r (λ n → ignore n t))) (unify h)
y : Nat
y = probe
|}
          definition
      in
      accepts
        (source "ignore : Nat → Term → Nat\nignore n _ = n"
        ^ "ok : y ≡ 2\nok = refl\n");
      rejects
        (source "postulate ignore : Nat → Term → Nat")
        "unsupported: quoteTC of a value that holds a withheld term");
  it "should identify a projection forwarded from its record argument"
    (fun () ->
      let source alias domain pragma =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

record Order (A : Set) : Set₁ where
  field rel : A → A → Set
open Order {{...}}
instance
  ord : Order Nat
  ord .rel a b = a ≡ b
|}
        ^ alias ^ {|
flip : ∀ {A : Set} {{_ : |} ^ domain
        ^ {| A}} → A → A → Set
flip a b = rel b a
inspect : Term → Term → TC ⊤
inspect (def (quote Order.rel) _) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
|}
        ^ pragma
        ^ {|
data Box : Set where
  box : Nat → Box
test : ∀ (n : Nat) → Box → flip n n
test n (box (suc k)) = probe
test n (box zero) = refl
|}
      in
      accepts ~bare:true (source "" "Order" "");
      rejects ~bare:true
        (source "Alias : Set → Set₁\nAlias A = Order A\n" "Alias" "")
        "withheld reflection";
      rejects ~bare:true
        (source "" "Order" "{-# NOT_PROJECTION_LIKE flip #-}\n")
        "withheld reflection");
  it "should inspect a proof domain behind a transparent arrow" (fun () ->
      let source endpoint =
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
neg : Set → Set
neg A = A → ⊤
postulate proof : ∀ {x y : Nat} → x ≡ y → neg (x ≡ |}
        ^ endpoint ^ {|)
test : ∀ n → n ≡ n → ⊤
test n p = proof p probe
|}
      in
      accepts ~bare:true (source "y");
      rejects ~bare:true (source "suc y") "!=<");
  it "should preserve a generated result parameter in a constructor proof"
    (fun () ->
      let source endpoint =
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
data Tag (n : Nat) : Set where
  tag : Nat → Tag n
postulate choose : (n : Nat) → Tag n
data Wrap (P : Set) : Set where
  wrap : P → Wrap P
alias : Nat → Set
alias n = n ≡ |}
        ^ endpoint
        ^ {|
test : ∀ {n} → Wrap (alias n)
test {n} with choose n
... | tag k = wrap probe
|}
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "suc n") "!=<");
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
        ))
