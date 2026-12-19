let accepts, rejects = Source_cases.(accepts, rejects)

let register_contraction it =
  it "should keep the excluded family when reducing a product notation field"
    (fun () ->
      let source name =
        Printf.sprintf
          {|{-# OPTIONS --cubical #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Bool using (false; true)
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
record Arrow : Set₁ where
  field arr : (A : Set) → (A → Set) → Set
open Arrow
make : (A : Set) → (A → Set) → Set
make A B = (x : A) → B x
F : Nat → Set
F _ = Nat
use : {A : Set} → arr (record { arr = make }) A (λ n → F zero) → (Nat → A) → Nat
use f g = f (g zero)
proof : (n : Nat) → F n
proof n = n
observe : Term → Term → TC ⊤
observe h (pi _ (abs _ (def f _))) with primQNameEquality f (quote %s)
... | true = unify h (def (quote proof) [])
... | false = typeError (strErr "unexpected family" ∷ [])
observe _ _ = typeError (strErr "unexpected family" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote F ∷ []) (bindTC (inferType h) λ t →
    bindTC (reduce t) (observe h))
result : Nat
result = use solve (λ x → x)
|}
          name
      in
      accepts ~bare:true (source "F");
      rejects ~bare:true (source "make") "unexpected family");
  it "should pass a reflected polymorphic variable at its full type" (fun () ->
      let source result =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection

apply : ({X : Set} → X → X) → Nat
apply f = f zero

test : ({Y : Set} → Y → |}
        ^ result
        ^ {|) → Nat
test f = unquote λ h → unify h (def (quote apply)
  (arg (arg-info visible (modality relevant quantity-ω)) (var 0 []) ∷ []))
|}
      in
      accepts ~bare:true (source "Y");
      rejects ~bare:true (source "Nat") "!=");
  it "should expose the original field under an applied module in a path goal"
    (fun () ->
      let source field =
        {|{-# OPTIONS --cubical #-}
module test where
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (false)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Reflection using
  (Term; TC; typeError; strErr; def; arg; unify; inferType; reduce; bindTC; withReduceDefs)

record R (A : Set) : Set where
  field op other : A → A

refl : {n : Nat} → n ≡ n
refl {n} i = n

inspect : Term → Term → TC ⊤
inspect (def (quote PathP) (_ ∷ _ ∷ arg _ (def (quote R.|}
        ^ field
        ^ {|) (_ ∷ _ ∷ _ ∷ [])) ∷ _ ∷ [])) h =
  unify h (def (quote refl) [])
inspect _ _ = typeError (strErr "wrong field" ∷ [])

macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote R.op ∷ []) (
    bindTC (inferType h) λ t → bindTC (reduce t) λ v → inspect v h)

module _ (r : R Nat) where
  open module X = R r
  test : {x : Nat} → op x ≡ op x
  test = solve
|}
      in
      accepts ~bare:true (source "op");
      rejects ~bare:true (source "other") "wrong field");
  it "should preserve a written endpoint while solving a path relation"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let prelude =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
record Comp (P Q R : Bool → Bool → Set) : Set where
  field comp : ∀ {x y z} → P x y → Q y z → R x z
postulate
  join : Comp _≡_ _≡_ _≡_
instance
  paths : Comp _≡_ _≡_ _≡_
  paths = join
step : ∀ {P Q R} ⦃ c : Comp P Q R ⦄ (x : Bool) {y z} → P x y → Q y z → R x z
step ⦃ c ⦄ x p q = Comp.comp c p q
done : (x : Bool) → x ≡ x
done x i = x
mark : Bool → Bool
mark b = b
{-# NOINLINE mark #-}
macro
  inspect : Bool → Term → TC ⊤
  inspect b h = bindTC (inferType h) λ where
    (def _ (_ ∷ _ ∷ arg _ (def n _) ∷ _)) → bindTC (quoteTC (done b)) (unify h)
    (meta m _) → blockOnMeta m
    _ → typeError []
|}
      in
      let source nested point =
        prelude ^ {|goal : true ≡ true
goal = |}
        ^ (if nested then "step true (done true) " else "")
        ^ "(step (mark true) (inspect " ^ point ^ ") (done true))\n"
      in
      let check nested =
        accepts ~bare:true ~options (source nested "true");
        rejects ~bare:true ~options (source nested "false")
          "false false !=< PathP"
      in
      check false;
      check true;
      let split point =
        prelude
        ^ {|
goal : Bool → true ≡ true
goal true = step (mark yes) (inspect |}
        ^ point
        ^ {|) (done true)
  where
    yes : Bool
    yes = true
goal false = done true
|}
      in
      accepts ~bare:true ~options (split "true");
      rejects ~bare:true ~options (split "false") "false false !=< PathP");
  it "should expose only the available arguments of an excluded goal" (fun () ->
      let source action tail =
        {|
module test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
T : Nat → Set → Set
T n A = Nat
inspect : Term → Term → TC ⊤
inspect (def (quote T) (arg _ n ∷ arg _ _ ∷ [])) h = unify h n
inspect _ h = typeError []
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote T ∷ [])
    (bindTC (inferType h) λ ty → bindTC (reduce ty) λ t →
      |}
        ^ action ^ ")\n" ^ tail
      in
      let use = "catchTC (typeError (termErr t ∷ [])) (inspect t h)" in
      let call =
        {|
give : {A : Set} (n : Nat) → T n A → A → Nat
give n m _ = m
test : (n : Nat) → Nat
test n = give n solve zero
|}
      in
      accepts ~bare:true (source use (call ^ "ok : test 3 ≡ 3\nok = refl\n"));
      rejects ~bare:true
        (source use (call ^ "bad : test 3 ≡ 4\nbad = refl\n"))
        "!=";
      rejects ~bare:true
        (source "typeError (termErr t ∷ [])" call)
        "an error that shows a term once a reflection is withheld";
      rejects ~bare:true
        (source "inspect t h"
           {|
give : {A : Set} (n : Nat) → T n A → Nat
give n m = m
test : (n : Nat) → Nat
test n = give n solve
|})
        "unsolved metavariable");
  it "should preserve the written parameter in a restricted field goal"
    (fun () ->
      let source range =
        {|
module test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
record Pack (A : Set) : Set where
  constructor pack
  field out : A
T : Nat → Set
T n = Nat
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote T ∷ [])
    (bindTC (inferType h) λ ty → bindTC (reduce ty) λ where
      (pi _ (abs _ (def (quote T) (_ ∷ [])))) →
        unify h (lam visible (abs "x" (var 0 [])))
      _ → typeError (strErr "wrong domain" ∷ []))
module _ (n : Nat) where
  test : Pack (Nat → |}
        ^ range ^ {|)
  test = pack solve
|}
      in
      accepts ~bare:true (source "T n");
      rejects ~bare:true (source "Nat") "wrong domain");
  it "should infer the index of a projected family application" (fun () ->
      let source result =
        {|
module test where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
record Box (n : Nat) : Set₁ where
  field carrier : Set
macro
  inspect : Set → Term → TC ⊤
  inspect A h = bindTC (quoteTC A) λ t → bindTC (reduce t) λ where
    (def (quote Box.carrier) (_ ∷ arg _ x ∷ [])) → bindTC (inferType x) λ ty →
      bindTC (reduce ty) λ where
        (def (quote Box) (arg _ k ∷ [])) → unify h k
        _ → typeError (strErr "wrong type" ∷ [])
    _ → typeError (strErr "unexpected projection" ∷ [])
test : (f : (n : Nat) → Box n) → Nat → Nat
test f n = inspect (Box.carrier (f n))
ok : (f : (n : Nat) → Box n) → test f 7 ≡ |}
        ^ result ^ {|
ok f = refl
|}
      in
      accepts ~bare:true (source "7");
      rejects ~bare:true (source "8") "!=");
  it "should contract an inferred path in a generated projection clause"
    (fun () ->
      let generated codomain =
        Printf.sprintf
          {|
{-# OPTIONS --cubical #-}
module test where

open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection using
  (Name; TC; bindTC; quoteTC; defineFun; clause; arg; arg-info; visible;
   modality; relevant; quantity-ω; proj)

record Box (A : Set) : Set where
  field value : A

generate : {A B : Set} → Name → (A → B) → TC ⊤
generate n f = bindTC (quoteTC f) λ t →
  defineFun n (clause []
    (arg (arg-info visible (modality relevant quantity-ω))
      (proj (quote Box.value)) ∷ []) t ∷ [])

module _ {A : Set} {x y : A} (p : x ≡ y) where
  Family : (x ≡ y) → Set
  Family q = PathP (λ i → q i ≡ q i) (λ _ → x) (λ _ → y)

  same : {q : x ≡ y} → Family q → Family q
  same s = s

  result : Box (Family p → %s)
  unquoteDef result = generate result same
|}
          codomain
      in
      accepts ~bare:true (generated "Family p");
      rejects ~bare:true (generated "A") "!=<");
  it "should contract lambdas but not projections of their variable" (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Reflection

info : Visibility → ArgInfo
info v = arg-info v (modality relevant quantity-ω)
vArg hArg iArg : {A : Set} → A → Arg A
vArg = arg (info visible)
hArg = arg (info hidden)
iArg = arg (info instance′)

one : Nat → Nat
one x = x
inst : {{x : Nat}} → Nat
inst {{x}} = x

r1 : quoteTerm (λ (p : Σ Nat (λ _ → Nat)) → p .fst) ≡ lam visible (abs "p" (def (quote fst) (hArg unknown ∷ hArg unknown ∷ hArg unknown ∷ hArg unknown ∷ vArg (var 0 []) ∷ [])))
r1 = refl
r2 : quoteTerm (λ (x : Nat) → one x) ≡ def (quote one) []
r2 = refl
r3 : quoteTerm (inst {{1}}) ≡ def (quote inst) (iArg (lit (nat 1)) ∷ [])
r3 = refl
r4 : quoteTerm (λ (g : (Nat → Nat) → Nat → Nat) (x : Nat) → g (λ y → y) x) ≡ lam visible (abs "g" (var 0 (vArg (lam visible (abs "y" (var 0 []))) ∷ [])))
r4 = refl
r5 : quoteTerm (λ (h : Set → Nat → Nat) (x : Nat) → h (Nat → Nat) x) ≡ lam visible (abs "h" (var 0 (vArg (pi (vArg (def (quote Nat) [])) (abs "_" (def (quote Nat) []))) ∷ [])))
r5 = refl
r6 : quoteTerm (λ (h : Set₁ → Nat → Nat) (x : Nat) → h Set x) ≡ lam visible (abs "h" (var 0 (vArg (agda-sort (lit 0)) ∷ [])))
r6 = refl
r7 : quoteTerm (λ (f : Nat → Nat → Nat) (x : Nat) → f x x) ≡ lam visible (abs "f" (lam visible (abs "x" (var 1 (vArg (var 0 []) ∷ vArg (var 0 []) ∷ [])))))
r7 = refl
r8 : quoteTerm (λ (h : (Nat → Nat) → Nat → Nat) (x : Nat) → h (λ y → x) x) ≡ lam visible (abs "h" (lam visible (abs "x" (var 1 (vArg (lam visible (abs "y" (var 1 []))) ∷ vArg (var 0 []) ∷ [])))))
r8 = refl
|})

let register it =
  it "should quote a predecessor inferred by matching a natural literal"
    (fun () ->
      let source predecessor =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection
postulate
  At : Nat → Set
  use : {n : Nat} → At (suc n) → Nat
  p : At 2
pattern v x = arg (arg-info visible (modality relevant quantity-ω)) x
pattern h x = arg (arg-info hidden (modality relevant quantity-ω)) x
test : quoteTerm (use p) ≡ def (quote use) (h (%s) ∷ v (def (quote p) []) ∷ [])
test = refl
|}
          predecessor
      in
      accepts ~bare:true (source "lit (nat 1)");
      rejects ~bare:true
        (source "con (quote suc) (v (con (quote zero) []) ∷ [])")
        "!=<");
  it "should preserve constructor syntax from a lifted let instance" (fun () ->
      let source number =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection
record Box : Set where
  constructor box
  field n : Nat
read : {A : Set} → ⦃ b : Box ⦄ → A → Nat
read ⦃ b ⦄ _ = Box.n b
open import Agda.Builtin.Unit using (⊤)
macro
  keep : Term → Term → TC ⊤
  keep t h = bindTC (quoteTC t) (unify h)
quoted : Nat → Term
quoted n =
  let instance b : Box
               b = box (suc zero)
  in keep (read n)
pattern v x = arg (arg-info visible (modality relevant quantity-ω)) x
pattern h x = arg (arg-info hidden (modality relevant quantity-ω)) x
pattern i x = arg (arg-info instance′ (modality relevant quantity-ω)) x
check : quoted zero ≡ def (quote read) (h (def (quote Nat) []) ∷ i (con (quote box) (v (%s) ∷ [])) ∷ v (var 0 []) ∷ [])
check = refl
|}
          number
      in
      accepts ~bare:true
        (source "con (quote suc) (v (con (quote zero) []) ∷ [])");
      rejects ~bare:true (source "lit (nat 1)") "!=<");
  it "should use a hidden record parameter to quote the applied field's binders"
    (fun () ->
      let source binder =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection using
  (Term; var; def; Arg; modality; relevant; quantity-ω; arg; arg-info;
   hidden; visible; unknown)
open import Agda.Builtin.Equality using (_≡_; refl)
record Box (A : Set) : Set where
  field pick : A
h v : Term → Arg Term
h = arg (arg-info hidden (modality relevant quantity-ω))
v = arg (arg-info visible (modality relevant quantity-ω))

p : (b : Box ({n : Nat} → Nat → Nat)) (x : Nat) →
  quoteTerm (Box.pick b {x} x) ≡
  def (quote Box.pick) (h unknown ∷ v (var 1 []) ∷ %s (var 0 []) ∷ v (var 0 []) ∷ [])
p b x = refl
|}
          binder
      in
      accepts ~bare:true (source "h");
      rejects ~bare:true (source "v") "!=<");
  it
    "should retain hidden arguments of a projected function after normalisation"
    (fun () ->
      let source visibility =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection using
  (Term; TC; def; con; arg; arg-info; hidden; visible; unknown; unify;
   typeError; strErr; bindTC; inferType; normalise)

record Box (A : Set) : Set where
  field pick : A
data Tag : Nat → Set where
  ok : {x : Nat} → Tag x

inspect : Term → Term → TC ⊤
inspect (def (quote Tag) (arg _
          (def (quote Box.pick)
            (arg (arg-info hidden _) unknown ∷ arg (arg-info visible _) _ ∷
             arg (arg-info %s _) _ ∷ arg (arg-info visible _) _ ∷ [])) ∷ [])) h =
  unify h (con (quote ok) [])
inspect _ h = typeError (strErr "wrong visibility" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ t → bindTC (normalise t) (λ v → inspect v h))

p : (b : Box ({n : Nat} → Nat → Nat)) (x : Nat) → Tag (Box.pick b {x} x)
p b x = probe
|}
          visibility
      in
      accepts ~bare:true (source "hidden");
      rejects ~bare:true (source "visible") "wrong visibility");
  it "should number the variables of a clause as Agda does" (fun () ->
      (* Agda 2.8.0 accepts the same equations: the argument that the
         pattern [zero] takes apart is no variable of the clause. *)
      accepts
        "open import Agda.Builtin.Reflection\n\
         h : ℕ → ℕ → Term\n\
         h y zero = quoteTerm y\n\
         h y (suc n) = quoteTerm y\n\
         ok : h 0 0 ≡ var 0 []\n\
         ok = refl\n\
         ok2 : h 0 1 ≡ var 1 []\n\
         ok2 = refl\n");
  it "should quote a field alias at its original clause index" (fun () ->
      let source =
        {|
open import Agda.Builtin.Reflection using (Term; unknown; var)

data Less (n m : ℕ) : Set where
  diff : ∀ k (eq : m ≡ suc k + n) → Less n m

proof : ∀ {n} → Less n 1 → Term
proof {zero} _ = unknown
proof {suc n} (diff k eq) = quoteTerm eq

check : ∀ n k (e : 1 ≡ suc k + suc n) → proof {suc n} (diff k e) ≡ var |}
      in
      accepts (source ^ "0 []\ncheck n k e = refl\n");
      rejects (source ^ "1 []\ncheck n k e = refl\n") "!=");
  (* Agda 2.8.0 reflects [n] as [con (quote zero) []]. *)
  rejects
    "open import Agda.Builtin.Reflection\n\
     g : ℕ → Term\n\
     g n@zero = quoteTerm n\n\
     g n@(suc m) = quoteTerm m\n"
    "unsupported: quoteTerm of a variable that a pattern defines";
  let let_prefix =
    {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit

kind : Term → Nat
kind (def _ _) = 1
kind (con _ _) = 2
kind (var i _) = 3 + i
kind (lit _) = 0
kind _ = 8
macro
  see : Nat → Term → TC ⊤
  see n h = bindTC (quoteTC n) λ t → unify h (lit (nat (kind t)))
|}
  in
  it "should quote let values by their syntax instead of a lifted name"
    (fun () ->
      let test operand expected =
        Printf.sprintf
          {|
term : kind (quoteTerm (%s)) ≡ %d
term = refl
tc : see (%s) ≡ %d
tc = refl
|}
          operand expected operand expected
      in
      List.iter
        (fun (operand, expected) ->
          accepts ~bare:true (let_prefix ^ test operand expected))
        [
          ("let x = 1 in x", 0);
          ("let x = 1; y = suc x in y", 2);
          ("let x = 1 + 2 in x", 1);
          ("let f x = suc x in f 3", 2);
        ];
      rejects ~bare:true
        (let_prefix
       ^ "wrong : kind (quoteTerm (let x = 1 in x)) ≡ 1\nwrong = refl\n")
        "!=<";
      rejects ~bare:true
        (let_prefix ^ "wrong : see (let x = 1 in x) ≡ 1\nwrong = refl\n")
        "!=<";
      accepts ~bare:true
        (let_prefix
       ^ {|
original : quoteTerm (let x = 1 + 2 in x) ≡ quoteTerm (1 + 2)
original = refl
scoped : (n : Nat) → quoteTerm (let x = n in λ (y : Nat) → x) ≡ quoteTerm (λ (y : Nat) → n)
scoped n = refl
applied : (n : Nat) → quoteTerm (let f : Nat → Nat; f x = x + n in f 1) ≡ quoteTerm (1 + n)
applied n = refl
|}
        ));
  it "should charge the expanded occurrences of a shared let value" (fun () ->
      let run depth =
        let declarations =
          String.concat "; "
            (List.init depth (fun n ->
                 Printf.sprintf "x%d = x%d + x%d" (n + 1) n n))
        in
        let source =
          Printf.sprintf
            "test : Term\ntest = quoteTerm (let x0 = 1; %s in x%d)\n"
            declarations depth
        in
        Check.run ~max_steps:100_000 (Source.of_string (let_prefix ^ source))
      in
      ignore (Result.get_ok (run 3));
      Test.assert_eq ~expected:Check.Resource (Result.get_error (run 18)).kind)
