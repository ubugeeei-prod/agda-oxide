let accepts, rejects = Source_cases.(accepts, rejects)
let header, run = Metaprograms_sources_test.(header, run)

let register it =
  it "should supply equality endpoints before a macro inspects its goal"
    (fun () ->
      let source =
        header
        ^ {|
record Key (A : Set) : Set where
  field read : A → ℕ
open Key {{...}}
instance
  key : Key ℕ
  key .read x = x
macro
  prove : Term → TC ⊤
  prove h = bindTC (withNormalisation true (inferType h)) λ where
    (def _ _) → unify h (con (quote refl) [])
    _ → typeError []
need : (x : ℕ) → x ≡ 0 → ℕ
need x p = 7
result : ℕ
result = need (read zero) prove
postulate sumZero : (a b : ℕ) → a + b ≡ zero → b ≡ zero
postulate cancel : (a b c : ℕ) → (a + b) ≡ (a + c) → b ≡ c
join : ∀ {x y z : ℕ} → y ≡ x → y ≡ z → x ≡ z
join refl p = p
first : zero ≡ zero
first = refl
last : zero ≡ zero
last = join prove first
apply : ∀ {a b} {A : Set a} {B : A → Set b} → (∀ x → B x) → ∀ x → B x
apply f x = f x
flipEq : ∀ {a} {A : Set a} {x y : A} → x ≡ y → y ≡ x
flipEq refl = refl
|}
      in
      let applied n =
        source ^ "goal : " ^ n
        ^ " ≡ zero\ngoal = apply flipEq (join first prove)\n"
      in
      accepts (applied "zero");
      rejects (applied "1") "!=";
      let single a =
        source ^ "goal : zero ≡ zero\ngoal = sumZero " ^ a ^ " _ prove\n"
      in
      accepts (single "zero");
      rejects (single "1") "!=";
      accepts (source ^ "byGoal : zero ≡ zero\nbyGoal = cancel 2 _ _ prove\n");
      rejects (source ^ "bad : zero ≡ 1\nbad = cancel 2 _ _ prove\n") "!=");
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
  it "should find the macro hole inside a closed tactic alias" (fun () ->
      accepts
        {|
import Agda.Builtin.Reflection as R
import Agda.Builtin.Unit as U
Tactic = R.Term → R.TC U.⊤
Echo = R.Term → Tactic
macro
  echo : Echo
  echo t h = R.unify h t
  named : R.Name → Tactic
  named n h = R.bindTC (R.quoteTC n) (R.unify h)
applied : echo suc 1 ≡ 2
applied = refl
quoted : named suc ≡ quote suc
quoted = refl
|});
  it "should quote operands of checked and inferred mixfix macros" (fun () ->
      let source =
        {|import Agda.Builtin.Reflection as R
import Agda.Builtin.Unit as U
module Echo where
  macro
    _≈:_ : R.Term → ℕ → R.Term → R.TC U.⊤
    t ≈: k = R.unify t
    _:+_ : ℕ → R.Name → R.Term → R.TC U.⊤
    k :+ n = λ h → R.bindTC (R.quoteTC n) (R.unify h)

open Echo using (_≈:_; _:+_)
|}
      in
      accepts
        (source
       ^ {|x : ℕ
x = 1 ≈: 0
proof : x ≡ 1
proof = refl
inferred = suc 1 ≈: 0
inferred-proof : inferred ≡ 2
inferred-proof = refl
qualified : ℕ
qualified = suc 2 Echo.≈: 0
qualified-proof : qualified ≡ 3
qualified-proof = refl
named : (1 :+ suc) ≡ quote suc
named = refl
local : (ℕ → ℕ → ℕ) → ℕ
local _≈:_ = 1 ≈: 2
shadow-proof : local (λ _ n → n) ≡ 2
shadow-proof = refl
|}
        );
      rejects (source ^ "bad : ℕ\nbad = U.tt ≈: 0\n") "Nat !=< ⊤";
      rejects (source ^ "bad : ℕ\nbad = 1 ≈: U.tt\n") "⊤ !=< Nat";
      rejects
        (source ^ "bad : R.Name\nbad = 1 :+ (suc 0)\n")
        "quote needs a defined name";
      rejects (source ^ "bad : (1 ≈: 0) ≡ 2\nbad = refl\n") "!=<");
  it "should preserve the written domain when unfolding a macro result"
    (fun () ->
      let source argument =
        {|
import Agda.Builtin.Reflection as R
import Agda.Builtin.Unit as U
Tactic = R.Term → R.TC U.⊤
Arg = R.Term
macro
  echo : Arg → Tactic
  echo t h = R.unify h t
test : ℕ
test = echo |}
        ^ argument ^ "\n"
      in
      accepts (source "(quoteTerm (suc 1))");
      rejects (source "(suc 1)") "!=<");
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
      accepts
        (operations
       ^ "open import Agda.Builtin.Equality\n\
          isDef : Term → ℕ\n\
          isDef (def _ _) = 1\n\
          isDef _ = 0\n\
          y : ℕ\n\
          y = unquote λ h → bindTC (inferType h) λ t → unify h (lit (nat \
          (isDef t)))\n\
          ok : y ≡ 1\n\
          ok = refl\n");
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
        "non-canonical abstraction")
