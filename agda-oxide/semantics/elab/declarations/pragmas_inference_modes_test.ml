let accepts, prelude, rejects = Source_cases.(accepts, prelude, rejects)

let register it =
  it "should bind the IO builtin of the embedded module" (fun () ->
      (* Agda.Builtin.IO declares its polarities, which --safe allows only
         in an embedded module, and binds a postulate as IO under --safe. *)
      accepts ~options:"{-# OPTIONS --safe #-}\n"
        {|
open import Agda.Builtin.IO
open import Agda.Primitive

Action : ∀ {a} → Set a → Set a
Action A = IO A
|};
      let binding declaration =
        declaration ^ "\n{-# BUILTIN IO Command #-}\n"
      in
      accepts (binding "postulate Command : Set → Set");
      rejects
        (binding "postulate Command : Set")
        "IO needs a postulate of type Set → Set";
      rejects
        (binding "data Command (A : Set) : Set where")
        "The argument to BUILTIN IO must be a postulated name";
      (* A pragma for a name the block does not declare is ignored with a
         warning, as in pinned Agda 2.8.0. *)
      accepts "{-# POLARITY ℕ ++ #-}\n");
  it "should ensure that options restrict what is accepted" (fun () ->
      accepts ~options:"{-# OPTIONS --safe --without-K #-}\n" "x : ℕ\nx = 0\n";
      rejects ~options:"{-# OPTIONS --safe #-}\n" "postulate\n  A : Set\n"
        "postulates are not allowed with --safe";
      accepts "postulate\n  A : Set\n";
      (* Later options override earlier ones. *)
      let uip = "uip : (x : ℕ) (p : x ≡ x) → p ≡ refl\nuip x refl = refl\n" in
      rejects ~options:"{-# OPTIONS --with-K --without-K #-}\n" uip "without K";
      accepts ~options:"{-# OPTIONS --with-K #-}\n" uip;
      (* Prop is named only with --prop, and a later --no-prop hides it. *)
      accepts ~options:"{-# OPTIONS --prop #-}\n" "data E : Prop where\n";
      rejects "data E : Prop where\n" "not in scope: Prop";
      rejects ~options:"{-# OPTIONS --prop --no-prop #-}\n"
        "open import Agda.Primitive\ndata E : Prop where\n" "Prop is disabled";
      (* In Agda, --with-K after --without-K turns erased matches back on,
         which enables erasure, as --erasure does. *)
      accepts ~options:"{-# OPTIONS --without-K --with-K #-}\n" "";
      accepts ~options:"{-# OPTIONS --erasure #-}\n" "");
  it "should infer a projected family's index from its retained call" (fun () ->
      let source left right =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)

record Point (A : Set) : Set where
  constructor point
  field
    elem : A

open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
module _ (Y@(X , x) : Σ Set (λ X → X)) where
  G : Nat → Set
  G zero = X
  G (suc _) = ⊤

  P : (k : Nat) → Point (G k)
  P zero = point x
  P (suc k) = point tt

  mul : {k l : Nat} → G k → G l → G (k + l)
  mul {zero} {zero} a b = a
  mul {zero} {suc l} a b = tt
  mul {suc k} {l} a b = tt

  law : {k l : Nat} (b : G l) → |}
        ^ left ^ " ≡ " ^ right
        ^ {|
  law {zero} {zero} b i = x
  law {zero} {suc l} b i = tt
  law {suc k} {l} b i = tt
|}
      in
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let product = "mul (Point.elem (P k)) b" in
      let target = "Point.elem (P (k + l))" in
      accepts ~bare:true ~options (source product target);
      accepts ~bare:true ~options (source target product);
      rejects ~bare:true ~options
        (source "mul (Point.elem (P l)) b" target)
        "!=<";
      rejects ~bare:true ~options:"{-# OPTIONS --safe --cubical #-}\n"
        (source product target) "unsolved metavariable");
  it "should compare two wrappers of the same stuck function in lossy mode"
    (fun () ->
      let source left right last =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
pred : Nat → Nat
pred zero = zero
pred (suc n) = n
a b : Nat → Nat
a n = pred n
b n = pred n
law : (x : Nat) → %s x ≡ %s x
law x i = %s x
test : (x : Nat) → %s x ≡ %s
test x = law _
|}
          left left left right last
      in
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      accepts ~bare:true ~options (source "a" "b" "b x");
      accepts ~bare:true ~options (source "b" "a" "a x");
      rejects ~bare:true ~options (source "a" "b" "b (suc x)") "!=<";
      rejects ~bare:true ~options:"{-# OPTIONS --safe --cubical #-}\n"
        (source "a" "b" "b x") "unsolved metavariable");
  it "should infer a fold argument through a wrapper only in lossy mode"
    (fun () ->
      let source last =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc; zero; _+_)
open import Agda.Builtin.Cubical.Path using (_≡_)

data Fin : Nat → Set where
  fz : ∀ {n} → Fin (suc n)
  fs : ∀ {n} → Fin n → Fin (suc n)

fold : ∀ {n} → (Nat → Nat → Nat) → Nat → (Fin n → Nat) → Nat
fold {zero} _ b _ = b
fold {suc n} f b v = f (v fz) (fold f b (λ i → v (fs i)))

sum : ∀ {n} → (Fin n → Nat) → Nat
sum = fold _+_ zero

law : ∀ {n} (v : Fin n → Nat) → fold _+_ zero v ≡ fold _+_ zero v
law v _ = fold _+_ zero v

test : ∀ {n} (x y : Fin n → Nat) → sum x ≡ sum %s
test x y = law _
|}
          last
      in
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      accepts ~bare:true ~options (source "x");
      rejects ~bare:true ~options (source "y") "!=<";
      rejects ~bare:true ~options:"{-# OPTIONS --safe --cubical #-}\n"
        (source "x") "unsolved metavariable");
  it "should only pair aligned level joins in lossy argument inference"
    (fun () ->
      let options = "{-# OPTIONS --without-K --lossy-unification #-}\n" in
      let source ?(block = "abstract") kind actual =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level; _⊔_)
data Box (l : Level) : Set l where
  box : Box l
postulate
  F : {a : Level} (b c : Level) (X : %s (a ⊔ b ⊔ c)) → Set
  elem : {a b c : Level} (X : %s (a ⊔ b ⊔ c)) → F {a} b c X
module _ (a b c : Level) (X : %s (%s)) where
  %s
    f : F b c X
    f = elem {_} {b} {c} X
|}
          kind kind kind actual block
      in
      let aligned = source "Box" "a ⊔ b ⊔ c" in
      let missing = "Missing type signature for abstract definition f." in
      accepts ~bare:true ~options aligned;
      accepts ~bare:true ~options (source ~block:"" "Box" "a ⊔ b ⊔ c");
      rejects ~bare:true aligned missing;
      rejects ~bare:true ~options (source "Set" "a ⊔ b ⊔ c") missing;
      rejects ~bare:true ~options (source "Box" "b ⊔ a ⊔ c") missing);
  it "should keep unmarked functions out of first-order inference" (fun () ->
      let options =
        "{-# OPTIONS --safe --no-require-unique-meta-solutions #-}\n"
      in
      let family = "F : ℕ → ℕ\nF zero = 0\nF (suc n) = 0\n" in
      let use =
        "use : {n : ℕ} → F n ≡ 0 → ℕ\n\
         use x = 0\n\
         test : F 1 ≡ 0 → ℕ\n\
         test x = use "
      in
      accepts ~options (family ^ use ^ "{1} x\n");
      rejects ~options (family ^ use ^ "x\n") "unsolved metavariable";
      let marked = family ^ "{-# INJECTIVE_FOR_INFERENCE F #-}\n" in
      let inferred = marked ^ use ^ "x\n" in
      accepts ~options inferred;
      rejects inferred "unsolved";
      rejects ~options:"{-# OPTIONS --require-unique-meta-solutions #-}\n"
        inferred "unsolved";
      rejects ~options
        (marked ^ "G : ℕ → ℕ\nG x = F x\ntest : G 1 ≡ G _\ntest = refl\n")
        "unsolved");
  it "should export only declaration-site inference marks" (fun () ->
      let options =
        "{-# OPTIONS --safe --no-require-unique-meta-solutions #-}\n"
      in
      let family =
        "{-# OPTIONS --safe #-}\n\
         module Family where\n\
         open import Agda.Builtin.Nat\n\
         F : Nat → Nat\n\
         F zero = 0\n\
         F (suc n) = 0\n"
      in
      let mark = "{-# INJECTIVE_FOR_INFERENCE F #-}\n" in
      let header =
        "module Test where\n\
         open import Agda.Builtin.Nat\n\
         open import Agda.Builtin.Equality\n"
      in
      let use = "test : F 1 ≡ F _\ntest = refl\n" in
      let direct = header ^ "open import Family\n" in
      let modules = [ ("Family", family ^ mark) ] in
      accepts ~bare:true ~options ~modules (direct ^ use);
      rejects ~bare:true ~modules (direct ^ use) "unsolved";
      let modules =
        [
          ("Family", family);
          ( "Other",
            "{-# OPTIONS --safe #-}\n\
             module Other where\n\
             open import Family public\n" ^ mark );
        ]
      in
      accepts ~bare:true ~options ~modules (direct ^ mark ^ use);
      rejects ~bare:true ~options ~modules
        (header ^ "open import Other\n" ^ use)
        "unsolved");
  it "should diagnose inapplicable inference marks" (fun () ->
      let fatal source warning =
        rejects ~bare:true ~options:"{-# OPTIONS --warning=error #-}\n" source
          warning
      in
      fatal "{-# INJECTIVE_FOR_INFERENCE Missing #-}\n" "[NotInScope]";
      fatal "data D : Set where\n{-# INJECTIVE_FOR_INFERENCE D #-}\n"
        "[UselessPragma]";
      fatal "data D : Set where\n  d : D\n{-# INJECTIVE_FOR_INFERENCE d #-}\n"
        "[PragmaExpectsDefinedSymbol]");
  let plain = "{-# OPTIONS --safe #-}\n" in
  let lossy = "{-# OPTIONS --safe --lossy-unification #-}\n" in
  let sum = "sum : 3 + 4 ≡ _ + _\nsum = refl\n" in
  let later =
    {|require : {m n : ℕ} → m + n ≡ 3 + 4 → m ≡ 2 → n ≡ 5 → ℕ
require {m} _ _ _ = m
result : ℕ
result = require refl refl refl
|}
  in
  it "should compare unreduced arguments only in lossy mode" (fun () ->
      accepts ~options:lossy sum;
      List.iter
        (fun options -> rejects ~options sum "unsolved metavariable")
        [
          plain;
          "{-# OPTIONS --safe --lossy-unification --no-lossy-unification #-}\n";
          "{-# OPTIONS --safe --no-require-unique-meta-solutions #-}\n";
        ]);
  it "should preserve nested applications and solved hidden endpoints"
    (fun () ->
      let nested = "sum : (3 + 4) + 5 ≡ (_ + _) + _\nsum = refl\n" in
      let hidden =
        "again : {x : ℕ} → x ≡ x\nagain = refl\n"
        ^ "sum : 3 + 4 ≡ _ + _\nsum = again\n"
      in
      List.iter
        (fun source ->
          accepts ~options:lossy source;
          rejects ~options:plain source "unsolved metavariable")
        [ nested; hidden ]);
  it "should infer nested pair families after pruning in lossy mode" (fun () ->
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let source last =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
data Box (A : Set) (B : A → Set) : Set where
  [_] : (a : A) → Box A B
elim : {A : Set} {B : A → Set} {P : Box A B → Set} → (∀ a → P [ a ]) → ∀ x → P x
elim f [ a ] = f a
end : ∀ {A : Set} (x : A) → x ≡ x
end x i = x
module M (C : Set) (G A : C → Set) where
  Raw = Σ C (λ c → Σ (G c) (λ _ → A c))
  Q = Box Raw (λ _ → C)
  test : (q : Q) → q ≡ q
  test = elim λ (c , g , a) → end [ c , g , |}
        ^ last ^ " ]\n"
      in
      accepts ~bare:true ~options (source "a");
      rejects ~bare:true ~options (source "g") "!=<");
  it "should keep projected family calls through hidden argument insertion"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let source ?(codomain = "F p n") ?(plus = "plus") ?(rhs = "fst f zero")
          body =
        {|open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
P = Σ Set (λ A → A)
F : P → Nat → Set
F p zero = fst p
F p (suc n) = Nat
plus : {p : P} {n : Nat} → F p n → F p n → F p n
plus x y = x
abstract
  s : {p : P} {n : Nat} (f : Σ (Nat → |}
        ^ codomain ^ ") (λ _ → Nat)) → " ^ plus
        ^ " (fst f zero) (fst f zero) ≡ " ^ rhs ^ "\n  s {n = n} f _ = " ^ body
        ^ "\n"
      in
      let valid = source "fst f zero" in
      accepts ~bare:true ~options valid;
      rejects ~bare:true ~options:"{-# OPTIONS --safe --cubical #-}\n" valid
        "Missing type signature";
      let hidden index =
        source
          ~codomain:("{x : Nat} → F p " ^ index)
          ~plus:"plus {p} {n}" ~rhs:"fst f zero {n}" "fst f zero {n}"
      in
      accepts ~bare:true ~options (hidden "x");
      let reject = rejects ~bare:true ~options in
      reject (hidden "(suc x)") "Nat !=< F p n";
      reject (source ~plus:"plus {p} {suc n}" "fst f zero") "F p n !=< Nat";
      reject (source "fst f (suc zero)") "at the endpoint i0";
      reject (source ~rhs:"fst f (suc zero)" "fst f zero") "at the endpoint i1";
      reject (source "_") "unsolved metavariable");
  it "should compare a blocked family at an inferred index in lossy mode"
    (fun () ->
      let source =
        {|open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
P = Σ Set (λ A → A)
F : P → Nat → Set
F p zero = fst p
F p (suc n) = Nat
pt : {n : Nat} {p : P} → F p n
pt {zero} {p} = snd p
pt {suc n} = zero
|}
      in
      let generalized domain arg =
        source
        ^ {|private variable pp : P
use : (A : F pp (suc zero) → Set) (x : |}
        ^ domain
        ^ {|) → A x → Nat
use A x a = zero
goal : (p : P) → Nat
goal p = use {p} (λ _ → Nat) |}
        ^ arg ^ " zero\n"
      in
      accepts ~bare:true ~options:lossy (generalized "_" "pt");
      accepts ~bare:true ~options:lossy (generalized "F pp (suc zero)" "pt");
      rejects ~bare:true ~options:"{-# OPTIONS --safe #-}\n"
        (generalized "_" "pt") "unsolved metavariable";
      rejects ~bare:true ~options:lossy
        (generalized "_" "(pt {zero} {p})")
        "!=< Nat";
      rejects ~bare:true ~options:lossy (generalized "_" "_")
        "unsolved metavariable";
      let after =
        {|test : (p : P) (n : Nat) (A : F p (suc zero) → Set) → Set
test p zero A = Nat
test p (suc n) A = A |}
      in
      let before =
        {|test : (p : P) (A : F p (suc zero) → Set) (n : Nat) → Set
test p A zero = Nat
test p A (suc n) = A |}
      in
      let exported =
        {|test : (p : P) (n : Nat) → F p (suc zero) → Set
test p zero a = Nat
test p (suc n) a = helper
  module _ where
  helper : Set
  helper = Nat
goal : (p : P) → Set
goal p = helper p zero |}
      in
      List.iter
        (fun split ->
          let check arg = source ^ split ^ arg ^ "\n" in
          accepts ~bare:true ~options:lossy (check "pt");
          rejects ~bare:true ~options:"{-# OPTIONS --safe #-}\n" (check "pt")
            "unsolved metavariable";
          rejects ~bare:true ~options:lossy (check "(pt {zero} {p})") "!=< Nat";
          rejects ~bare:true ~options:lossy (check "_") "unsolved metavariable")
        [ before; after; exported ];
      let test = source ^ "test : (p : P) (n : Nat) → F p n\ntest p n = pt" in
      let ends =
        {|
atZero : (p : P) → test p zero ≡ snd p
atZero p = refl
atSuc : (p : P) (n : Nat) → test p (suc n) ≡ zero
atSuc p n = refl
|}
      in
      accepts ~bare:true ~options:lossy (test ^ ends);
      accepts ~bare:true ~options:lossy (test ^ " {n = n}" ^ ends);
      accepts ~bare:true ~options:lossy
        (source
       ^ {|atZero : (p : P) → F p zero
atZero p = pt
atSuc : (p : P) (n : Nat) → F p (suc n)
atSuc p n = pt
|}
        );
      rejects ~bare:true ~options:"{-# OPTIONS --safe #-}\n" (test ^ "\n")
        "unsolved metavariable";
      rejects ~bare:true ~options:lossy (test ^ " {suc n} {p}\n")
        "Nat !=< F p n";
      rejects ~bare:true ~options:lossy
        (source
       ^ {|G : P → Nat → Set
G p zero = Nat
G p (suc n) = fst p
test : (p : P) (n : Nat) → G p n
test p n = pt {n} {p}
|}
        )
        "F p n !=< G p n";
      let projected =
        source
        ^ "test : (x y : Σ P (λ _ → Nat)) → F (fst x) (snd x)\ntest x y = pt"
      in
      accepts ~bare:true ~options:lossy (projected ^ "\n");
      rejects ~bare:true ~options:lossy (projected ^ " {snd y} {fst x}\n") "!=<");
  it "should retain a computed family under a constructor argument" (fun () ->
      let source =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
P = Σ Set (λ A → A)
data D (A : Set) : Set where
  nd : D A
data T (A : Set) : Set where
  wrap : A → T A
F : P → Nat → Set
F p zero = fst p
F p (suc n) = D (F p n)
pt : {n : Nat} {p : P} → F p n
pt {zero} {p} = snd p
pt {suc n} = nd
G : P → Nat → Set
G p n = T (F p (suc n))
test : {p : P} (n : Nat) → G p n
test n = wrap pt
|}
      in
      accepts ~bare:true ~options:lossy source;
      rejects ~bare:true ~options:"{-# OPTIONS --safe #-}\n" source
        "unsolved metavariable");
  it "should retry a pruned path argument during lossy comparison" (fun () ->
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let source carrier projection =
        {|open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma

infixr 9 _∘_
_∘_ : {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
    → (g : {a : A} → (b : B a) → C a b) → (f : (a : A) → B a) → (a : A) → C a (f a)
(g ∘ f) x = g (f x)

P = Σ Set (λ A → A)
typ : P → Set
typ = fst
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)
data W (A B : Set) (a : A) (b : B) : Set where
  inr : B → W A B a b
data JJ (A B : Set) : Set where
  inr : B → JJ A B
embed : {A B : P} → W (fst A) (fst B) (snd A) (snd B) → typ A × typ B
embed {A} {B} (inr y) = snd A , y
map : {A : Set} {B : A → Set} {x y : A} (f : (a : A) → B a) (p : x ≡ y)
      → PathP (λ i → B (p i)) (f x) (f y)
map f p i = f (p i)
module _ (D E : P) where
  pair : |}
        ^ carrier
        ^ {|
  pair = snd D , snd E
  lemma : (pair ≡ pair) → pair ≡ pair
  lemma p = map (embed ∘ inr ∘ |}
        ^ projection ^ {|) p
|}
      in
      let named = source "typ D × typ E" in
      accepts ~bare:true ~options (named "snd");
      rejects ~bare:true ~options (named "fst") "!=<";
      rejects ~bare:true ~options
        (source "fst D × fst E" "snd")
        "ambiguous constructor";
      rejects ~bare:true ~options:"{-# OPTIONS --safe --cubical #-}\n"
        (named "snd") "ambiguous constructor");
  it "should roll back a partial argument match before reducing the sum"
    (fun () ->
      let source expected =
        "require : {m : ℕ} → m + 0 ≡ 3 + 4 → m ≡ " ^ expected ^ " → ℕ\n"
        ^ "require {m} _ _ = m\nresult : ℕ\nresult = require refl refl\n"
      in
      (* The first argument gives m = 3, but 0 and 4 disagree. *)
      accepts ~options:lossy (source "7");
      rejects ~options:lossy (source "3") "!=<");
  it "should retain a successful lossy choice when a later proof disagrees"
    (fun () ->
      accepts ~options:plain later;
      rejects ~options:lossy later "!=<");
  it "should distinguish applications returning the same argument" (fun () ->
      let pick = {|pick : ℕ → ℕ → ℕ
pick zero x = x
pick (suc _) x = x
|} in
      accepts ~options:lossy
        (pick ^ "same : (x : ℕ) → pick 5 x ≡ pick _ x\nsame x = refl\n");
      rejects ~options:lossy
        (pick
       ^ {|require : (x : ℕ) {n : ℕ} → pick 5 x ≡ x → x ≡ pick n x → ℕ
require x {n} _ _ = n
result : ℕ → ℕ
result x = require x refl refl
|}
        )
        "unsolved metavariable");
  it "should leave an unused argument undetermined in lossy mode" (fun () ->
      rejects ~options:lossy
        {|drop : ℕ → ℕ → ℕ
drop zero n = 0
drop (suc m) n = m
same : drop 5 2 ≡ drop 5 _
same = refl
|}
        "unsolved metavariable");
  it "should respect projection-like functions during lossy inference"
    (fun () ->
      let projected =
        {|data Tag (A : Set) : Set where
  c d : ℕ → Tag A
value : {A : Set} → Tag A → ℕ
value (c n) = n
value (d n) = n
same : value {ℕ} (c 5) ≡ value {ℕ} _
same = refl
|}
      in
      rejects ~options:lossy projected "unsolved metavariable";
      accepts
        ~options:
          "{-# OPTIONS --safe --lossy-unification --no-projection-like #-}\n"
        projected;
      (* The same telescope alone does not make the function a projection. *)
      accepts ~options:lossy
        {|data Tag (A : Set) : Set where
  c d : Tag A
value : {A : Set} → Tag A → ℕ
value c = 0
value d = 0
same : value {ℕ} c ≡ value {ℕ} _
same = refl
|});
  it "should restore the caller's lossy mode after checking an import"
    (fun () ->
      let modules =
        [
          ("Plain", plain ^ "module Plain where\n" ^ prelude ^ later);
          ("Lossy", lossy ^ "module Lossy where\n" ^ prelude ^ sum);
        ]
      in
      accepts ~modules ~options:lossy ("import Plain\n" ^ sum);
      rejects ~modules ~options:lossy ("import Plain\n" ^ later) "!=<";
      accepts ~modules ~options:plain ("import Lossy\n" ^ later);
      rejects ~modules ~options:plain ("import Lossy\n" ^ sum)
        "unsolved metavariable");
  it "should infer an eta-expanded implicit argument of a lossy call" (fun () ->
      let lossy = "{-# OPTIONS --lossy-unification #-}\n" in
      let source expanded body =
        {|open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
record Str (A : Set) : Set where
  field one : A
open Str
Grp = Σ Set Str
record Hom (G H : Grp) : Set where
  field map : fst G → fst H
open Hom
kernel : {G H : Grp} → Hom G H → fst G → Set
kernel {H = H} f g = map f g ≡ one (snd H)
postulate
  P : Set → Set
  prop : {G H : Grp} (f : Hom G H) (x : fst G) →
         P (kernel {G = |}
        ^ expanded
        ^ {|} {H = H} f x)
test : (G H : Grp) (g : Hom G H) (x : fst G) → P (kernel g x)
test G H g x = |}
        ^ body ^ "\n"
      in
      let nested = source "fst G , record { one = one (snd G) }" in
      accepts ~options:lossy (nested "prop _ _");
      accepts ~options:lossy (source "G .fst , G .snd" "prop _ _");
      rejects (nested "prop _ _") "unsolved metavariable";
      rejects ~options:lossy (nested "prop {G = H} _ _") "unsolved metavariable";
      rejects ~options:lossy (nested "prop {H = G} _ _") "!=<";
      (* A signature checked without the option can store the expansion
         of a generalized argument. Its lossy client compares the call. *)
      let modules =
        [
          ( "Groups",
            {|module Groups where
open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_)
record Str {ℓ} (A : Set ℓ) : Set ℓ where
  field one : A
open Str public
Grp : ∀ ℓ → Set (lsuc ℓ)
Grp ℓ = Σ (Set ℓ) Str
record IsHom {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'}
  (M : Str A) (f : A → B) (N : Str B) : Set (ℓ ⊔ ℓ') where
  field pres : f (one M) ≡ one N
Hom : ∀ {ℓ ℓ'} → Grp ℓ → Grp ℓ' → Set (ℓ ⊔ ℓ')
Hom G H = Σ (fst G → fst H) (λ f → IsHom (snd G) f (snd H))
postulate P : ∀ {ℓ} → Set ℓ → Set ℓ
private variable
  ℓ ℓ' : Level
  G H : Grp ℓ
kernel : Hom G H → fst G → Set _
kernel {H = H} f g = fst f g ≡ one (snd H)
postulate prop : (f : Hom G H) (x : fst G) → P (kernel f x)
|}
          );
        ]
      in
      let client =
        {|open import Agda.Primitive using (lzero)
open import Agda.Builtin.Sigma using (fst)
open import Groups
test : (G H : Grp lzero) (g : Hom G H) (x : fst G) → P (kernel g x)
test G H g x = prop _ _
|}
      in
      accepts ~modules ~options:lossy client;
      rejects ~modules client "unsolved metavariable")
