let describe = Test.describe
let accepts, prelude, rejects = Source_cases.(accepts, prelude, rejects)

let () =
  describe "pragmas" @@ fun it ->
  let nat =
    {|
data N : Set where
  z : N
  s : N → N
{-# BUILTIN NATURAL N #-}
|}
  in

  let bool =
    {|
data B : Set where
  ff tt : B
{-# BUILTIN BOOL B #-}
{-# BUILTIN TRUE tt #-}
{-# BUILTIN FALSE ff #-}
|}
  in

  let equality =
    {|
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
|}
  in

  let strict_type =
    "∀ {a b : Level} {A : Set a} {B : A → Set b} (x : A) → ((y : A) → B y) → B \
     x"
  in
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
  it "should erase equality proofs only when their endpoints normalize alike"
    (fun () ->
      let erase = "open import Agda.Builtin.Equality.Erase\n" in
      accepts ~options:"{-# OPTIONS --safe --with-K #-}\n"
        (erase
       ^ "recover : (p : 1 + 1 ≡ 2) → primEraseEquality p ≡ refl\n\
          recover p = refl\n");
      rejects
        (erase
       ^ "stays : (p : 0 ≡ 1) → primEraseEquality p ≡ p\nstays p = refl\n")
        "!=<";
      rejects ~options:"{-# OPTIONS --safe --without-K #-}\n" erase
        "--without-K";
      rejects "primitive primEraseEquality : ℕ → ℕ\n"
        "does not have the type of the primitive");
  it "should respect the equality erasure warning under --without-K" (fun () ->
      let erase =
        "primitive primEraseEquality : ∀ {a} {A : Set a} {x y : A} → x ≡ y → x \
         ≡ y\n"
      in
      let options = "{-# OPTIONS --without-K #-}\n" in
      accepts ~options erase;
      rejects
        ~options:
          "{-# OPTIONS --without-K -Wignore -WWithoutKFlagPrimEraseEquality \
           -Werror #-}\n"
        erase "[WithoutKFlagPrimEraseEquality]";
      rejects
        ~options:
          "{-# OPTIONS --safe --without-K -WnoWithoutKFlagPrimEraseEquality #-}\n"
        erase "[SafeFlagWithoutKFlagPrimEraseEquality]";
      let options =
        "{-# OPTIONS --without-K -WnoWithoutKFlagPrimEraseEquality #-}\n"
      in
      accepts ~options
        (erase
       ^ "recover : (p : 1 + 1 ≡ 2) → primEraseEquality p ≡ refl\n\
          recover p = refl\n");
      rejects ~options
        (erase
       ^ "stays : (x y : ℕ) (p : x ≡ y) → primEraseEquality p ≡ p\n\
          stays x y p = refl\n")
        "!=<";
      rejects ~options "primitive primEraseEquality : ℕ → ℕ\n"
        "does not have the type of the primitive");
  it "should preserve the function eta distinction under data constructors"
    (fun () ->
      rejects
        {|open import Agda.Builtin.Equality.Erase
data Box : Set where
  box : (ℕ → ℕ) → Box
bad : (p : box (λ n → 0 + n) ≡ box (λ m → m)) → primEraseEquality p ≡ refl
bad p = refl
|}
        "!=<");
  it "should reject what --safe forbids even when agx does not implement it"
    (fun () ->
      rejects ~options:"{-# OPTIONS --safe --sized-types #-}\n" ""
        "[SafeFlagPragma] The --safe mode does not allow OPTIONS pragma \
         --sized-types";
      rejects ~options:"{-# OPTIONS --safe --cubical-compatible --with-K #-}\n"
        "" "pragmas --cubical-compatible and --with-K";
      rejects ~options:"{-# OPTIONS --safe --rewriting #-}\n" ""
        "[SafeFlagPragma]";
      rejects
        ~options:
          "{-# OPTIONS --safe --sized-types #-}\n\
           {-# OPTIONS --no-sized-types #-}\n"
        "" "[SafeFlagPragma]";
      rejects ~options:"{-# OPTIONS --without #-}\n" ""
        "[OptionError] Unrecognized option: --without";
      let safe = "{-# OPTIONS --safe #-}\n" in
      rejects ~options:safe
        "{-# TERMINATING #-}\nloop : ℕ → ℕ\nloop n = loop n\n"
        "[SafeFlagTerminating] Cannot use TERMINATING pragma with safe flag.";
      rejects ~options:safe
        "data Unit : Set where\n\
        \  unit : Unit\n\
         {-# COMPILE GHC Unit = data () (()) #-}\n"
        "[PragmaCompiled]";
      accepts ~options:safe
        "data Unit : Set where\n\
        \  unit : Unit\n\
         {-# FOREIGN GHC import Data.Bool #-}\n";
      (* Agda ignores an OPTIONS pragma after the module header. *)
      accepts "{-# OPTIONS --safe #-}\npostulate\n  A : Set\n");
  it "should check imports against the options of the imported module"
    (fun () ->
      let unsafe = ("Unsafe", "module Unsafe where\npostulate\n  A : Set\n") in
      let safe = "{-# OPTIONS --safe #-}\n" in
      rejects ~options:safe ~modules:[ unsafe ] "open import Unsafe\n"
        "[CoInfectiveImport] Importing module Unsafe not using the --safe flag \
         from a module which does.";
      (* A module checked once for one importer keeps its own options for the
         next. *)
      rejects
        ~modules:
          [
            unsafe;
            ( "Safe_user",
              "{-# OPTIONS --safe #-}\n\
               module Safe_user where\n\
               open import Unsafe\n" );
          ]
        "open import Unsafe\nopen import Safe_user\n"
        "Importing module Unsafe not using the --safe flag";
      accepts ~modules:[ unsafe ] "open import Unsafe\nB : Set\nB = A\n";
      let k =
        ( "K",
          "module K where\n\
           open import Agda.Builtin.Equality\n\
           uip : {A : Set} {x : A} (p : x ≡ x) → p ≡ refl\n\
           uip refl = refl\n" )
      in
      rejects ~options:"{-# OPTIONS --without-K #-}\n" ~modules:[ k ]
        "open import K\n" "not using the --without-K flag";
      rejects
        ~modules:
          [ ("Sized", "{-# OPTIONS --sized-types #-}\nmodule Sized where\n") ]
        "open import Sized\n" "[InfectiveImport]");
  (* Conformance with SafeImports in imports.agda (record 0461): checking
     each module's direct imports rejects exactly the programs in which a
     --safe module depends on one without --safe, and the error blames the
     --safe module whose direct import lacks the flag. Pinned Agda 2.8.0
     gives the same answers and the same blamed import. *)
  it "should blame the direct import as the safe import model does" (fun () ->
      let safe = "{-# OPTIONS --safe #-}\n" in
      let leaf = ("Leaf", "module Leaf where\npostulate\n  A : Set\n") in
      let safe_leaf =
        ( "Safe_leaf",
          safe ^ "module Safe_leaf where\ndata U : Set where\n  u : U\n" )
      in
      let middle options target =
        ( "Middle",
          options ^ "module Middle where\nopen import " ^ target ^ " public\n"
        )
      in
      rejects ~options:safe
        ~modules:[ leaf; middle "" "Leaf" ]
        "open import Middle\n"
        "Importing module Middle not using the --safe flag";
      rejects ~options:safe
        ~modules:[ leaf; middle safe "Leaf" ]
        "open import Middle\n" "Importing module Leaf not using the --safe flag";
      accepts ~options:safe
        ~modules:[ safe_leaf; middle safe "Safe_leaf" ]
        "open import Middle\n";
      accepts ~modules:[ leaf; middle "" "Leaf" ] "open import Middle\n";
      accepts
        ~modules:[ safe_leaf; middle safe "Safe_leaf" ]
        "open import Middle\n");
  it "should select projection notation without changing which terms check"
    (fun () ->
      let pack =
        {|record Pack : Set₁ where
  field
    Carrier : Set
    value : Carrier

open Pack
|}
      in
      let body = pack ^ "bad : Pack → Set\nbad p = value p\n" in
      let prefix = "{-# OPTIONS --no-postfix-projections #-}\n" in
      let postfix = "{-# OPTIONS --postfix-projections #-}\n" in
      rejects ~bare:true body "p .Carrier !=< Set";
      rejects ~bare:true ~options:(postfix ^ prefix) body "Carrier p !=< Set";
      rejects ~bare:true ~options:(prefix ^ postfix) body "p .Carrier !=< Set";
      accepts ~bare:true ~options:prefix
        (pack ^ "good : (p : Pack) → p .Carrier\ngood p = value p\n");
      let imported = prefix ^ "module Packed where\n" ^ pack in
      rejects ~bare:true
        ~modules:[ ("Packed", imported) ]
        "open import Packed\nopen Pack\nbad : Pack → Set\nbad p = value p\n"
        "p .Carrier !=< Set");
  let exact =
    "{-# OPTIONS -Wignore --exact-split -WUselessPragma \
     -WInvalidCatchallPragma -Werror #-}\n"
  in
  let mark = "{-# CATCHALL #-}\n" in
  let first = "f : Bool → Bool\nf true = false\n" in
  it "should suppress exact split warnings only on the marked clause" (fun () ->
      accepts ~options:exact (first ^ mark ^ "f _ = true\n");
      rejects ~options:exact (first ^ "f _ = true\n") "CoverageNoExactSplit";
      rejects ~options:exact
        ("f : Bool → Bool → Bool\nf true true = true\n" ^ mark
       ^ "f _ false = false\nf _ _ = true\n")
        "CoverageNoExactSplit");
  it "should flag a redundant catchall after checking the whole clause"
    (fun () ->
      accepts ~options:exact ("f : Bool → Bool\n" ^ mark ^ "f x = x\n");
      rejects ~options:exact
        (first ^ mark ^ "f false = true\n")
        "[UselessPragma] Superfluous CATCHALL pragma");
  it "should diagnose dangling and repeated catchall pragmas" (fun () ->
      rejects ~options:exact
        ("f : Bool → Bool\nf x = x\n" ^ mark)
        "InvalidCatchallPragma";
      rejects ~options:exact
        (first ^ mark ^ mark ^ "f _ = false\n")
        "InvalidCatchallPragma");
  it "should still check the body and coverage of a marked clause" (fun () ->
      rejects (first ^ mark ^ "f _ = zero\n") "!=< Bool";
      rejects
        ("f : Bool → Bool → Bool\nf true true = true\n" ^ mark
       ^ "f _ false = false\n")
        "incomplete pattern matching");
  it "should ensure that options that cannot be honoured are refused" (fun () ->
      rejects ~options:"{-# OPTIONS --type-in-type #-}\n" ""
        "unsupported: option";
      rejects ~options:"{-# OPTIONS --rewriting --confluence-check #-}\n" ""
        "unsupported: option --confluence-check";
      rejects ~options:"{-# OPTIONS --no-load-primitives #-}\n" ""
        "unsupported: option --no-load-primitives";
      (* Under --warning=error, a warning that agx does not decide could stop
         Agda. *)
      rejects ~options:"{-# OPTIONS -Werror #-}\n" ""
        "unsupported: --warning=error";
      rejects ~options:"{-# OPTIONS --exact-split -W error #-}\n" ""
        "unsupported: --warning=error, as agx does not decide the warning";
      accepts
        ~options:
          "{-# OPTIONS --warning=noUserWarning -WnoUnreachableClauses #-}\n"
        "");
  it "should make the implicit primitive import optional for each module"
    (fun () ->
      let options = "{-# OPTIONS --no-import-sorts #-}\n" in
      let qualified = "x : Agda.Primitive.Set1\nx = Agda.Primitive.Set\n" in
      accepts ~bare:true qualified;
      rejects ~bare:true ~options qualified "not in scope: Agda.Primitive.Set1";
      rejects ~bare:true ~options "data A : Set where\n" "not in scope: Set";
      rejects ~bare:true ~options "data A : Set₁ where\n" "not in scope: Set₁";
      rejects ~bare:true
        ~options:"{-# OPTIONS --cubical --no-import-sorts #-}\n"
        "postulate\n  A : SSet₁\n" "not in scope: SSet₁";
      accepts ~bare:true
        ~options:(options ^ "{-# OPTIONS --import-sorts #-}\n")
        "data A : Set where\n";
      accepts ~bare:true ~options
        ~modules:[ ("Ordinary", "module Ordinary where\ndata A : Set where\n") ]
        "open import Ordinary\na : A → A\na x = x\n");
  it "should resolve universe suffixes through the spelling in scope" (fun () ->
      let options = "{-# OPTIONS --no-import-sorts #-}\n" in
      accepts ~bare:true ~options
        {|open import Agda.Primitive as P renaming (Set to Type)
data Set : Type where
  a : Set

x : Type₁
x = Type0

y : P.Set2
y = Type1

w : P.Setω2
w = P.Setω₁
|};
      accepts ~bare:true ~options
        "open import Agda.Primitive renaming (Set to _X_X_)\n\
         x : _X_X₁_\n\
         x = _X_X_\n";
      accepts ~bare:true "pass : (Set₁ : Set) → Set\npass Set₁ = Set₁\n";
      rejects ~bare:true ~options
        "open import Agda.Primitive renaming (Set to Type)\n\
         data Type₁ : Type where\n"
        "duplicate definition of Type₁";
      rejects ~bare:true ~options
        {|open import Agda.Primitive using () renaming (Set to U)
data Set₁ : U where
open import Agda.Primitive using (Set)
postulate
  A : Set₁
|}
        "ambiguous name: Set₁");
  it "should allow fixed universe suffixes but reject explicit level arguments"
    (fun () ->
      let options = "{-# OPTIONS --no-universe-polymorphism #-}\n" in
      let levels = "open import Agda.Primitive using (Level; lzero)\n" in
      accepts ~bare:true ~options
        (levels
       ^ {|data High : Set₁ where
  high : High

fixed : Set₁
fixed = Set

sameLevel : Level → Level
sameLevel l = l
|}
        );
      rejects ~bare:true ~options
        (levels ^ "postulate\n  Bad : Set lzero\n")
        "Universe polymorphism is disabled";
      rejects ~bare:true ~options
        ("open import Agda.Primitive using (lsuc; lzero) renaming (Set to Type)\n"
       ^ "bad : Set₁\nbad = Type lzero\n")
        "Universe polymorphism is disabled";
      accepts ~bare:true
        ~options:(options ^ "{-# OPTIONS --universe-polymorphism #-}\n")
        (levels ^ "postulate\n  Good : Set lzero\n"));
  it "should apply universe polymorphism options to each module" (fun () ->
      let options = "{-# OPTIONS --safe --no-universe-polymorphism #-}\n" in
      let modules =
        [
          ( "Fixed",
            options
            ^ "module Fixed where\nopen import Agda.Builtin.Nat public\n" );
          ("Default", "{-# OPTIONS --safe #-}\nmodule Default where\n");
        ]
      in
      accepts ~bare:true ~options ~modules "open import Fixed\nn : Nat\nn = 0\n";
      rejects ~bare:true ~options ~modules "open import Default\n"
        "not using the --no-universe-polymorphism flag";
      accepts ~bare:true ~modules
        "open import Fixed\n\
         open import Agda.Primitive using (lzero)\n\
         postulate\n\
        \  Good : Set lzero\n");
  it "should put Level in its own universe when requested" (fun () ->
      let options = "{-# OPTIONS --safe --level-universe #-}\n" in
      let primitive = "open import Agda.Primitive\n" in
      accepts ~options
        (primitive
       ^ {|
LevelType : LevelUniv
LevelType = Level

twice : Level → Level
twice n = n ⊔ n

Family : Setω
Family = Level → Set

identity : ∀ {a} {A : Set a} → A → A
identity x = x

identity-check : identity 2 ≡ 2
identity-check = refl
|}
        );
      rejects ~options
        (primitive ^ "toLevel : ℕ → Level\ntoLevel _ = lzero\n")
        "funSort Set LevelUniv is not a valid sort";
      rejects ~options
        (primitive ^ "data Empty : LevelUniv where\n")
        "LevelUniv does not admit data or record definitions";
      rejects ~options
        (primitive ^ "record Empty : LevelUniv where\n")
        "LevelUniv does not admit data or record definitions");
  it "should use the importing module's level universe mode" (fun () ->
      let options = "{-# OPTIONS --safe --level-universe #-}\n" in
      let modules =
        [
          ( "Dedicated",
            options
            ^ "module Dedicated where\n\
               open import Agda.Primitive\n\
               U : Set₁\n\
               U = LevelUniv\n" );
          ("Ordinary", "{-# OPTIONS --safe #-}\nmodule Ordinary where\n");
        ]
      in
      accepts ~modules
        "open import Agda.Primitive\n\
         open import Dedicated\n\
         L : U\n\
         L = Level\n\
         Plain : Set\n\
         Plain = L\n";
      accepts ~options ~modules
        "open import Agda.Primitive\nopen import Dedicated\nL : U\nL = Level\n";
      rejects ~options ~modules "open import Ordinary\n"
        "not using the --level-universe flag");
  it "should ensure that pragmas that weaken checking are refused" (fun () ->
      rejects "{-# TERMINATING #-}\nloop : ℕ → ℕ\nloop n = loop n\n"
        "unsupported: pragma TERMINATING";
      rejects
        "{-# NO_POSITIVITY_CHECK #-}\n\
         data Bad : Set where\n\
        \  bad : (Bad → ℕ) → Bad\n"
        "unsupported: pragma NO_POSITIVITY_CHECK";
      rejects "postulate x : ℕ\n{-# REWRITE x #-}\n" "[NeedOptionRewriting]";
      (* Pragmas for code generation do not affect checking. *)
      accepts
        "id : ℕ → ℕ\nid n = n\n{-# INLINE id #-}\n{-# COMPILE GHC id = id #-}\n");
  it "should keep a NON_TERMINATING function stuck during checking" (fun () ->
      let held = "held : ℕ → ℕ\nheld n = zero\n" in
      let marked = "{-# NON_TERMINATING #-}\n" ^ held in
      let proof = "bad : held 0 ≡ 0\nbad = refl\n" in
      accepts (held ^ proof);
      accepts (marked ^ "same : held 0 ≡ held 0\nsame = refl\n");
      rejects (marked ^ proof) "!=<";
      rejects
        (marked ^ "opaque\n  unfolding held\n  bad : held 0 ≡ 0\n  bad = refl\n")
        "!=<";
      let modules = [ ("Held", "module Held where\n" ^ prelude ^ marked) ] in
      rejects ~modules ("open import Held using (held)\n" ^ proof) "!=<");
  it "should confine NON_TERMINATING to the marked signature" (fun () ->
      let mark = "{-# NON_TERMINATING #-}\n" in
      let loop = "spin : ℕ → ℕ\nspin n = spin n\n" in
      accepts (mark ^ loop);
      rejects loop "termination checking failed";
      rejects
        (mark ^ "held : ℕ → ℕ\nheld n = zero\n" ^ loop)
        "termination checking failed for spin";
      rejects (mark ^ "held : ℕ → ℕ\nheld n = true\n") "Bool !=< Nat";
      rejects
        (mark ^ "held : ℕ → ℕ\nheld zero = zero\n")
        "incomplete pattern matching";
      rejects (mark ^ "held : ℕ → ℕ\nheld n = _\n") "unsolved";
      rejects
        (mark
       ^ "held : ℕ → ℕ\nheld n = aux\n  where\n    aux : ℕ\n    aux = n\n")
        "NON_TERMINATING in a mutual group";
      rejects
        (mark ^ "data Bad : Set where\n")
        "unsupported: pragma NON_TERMINATING");
  it "should seal all names on a NON_TERMINATING signature together" (fun () ->
      let mark = "{-# NON_TERMINATING #-}\n" in
      let signature = "f g : ℕ → ℕ\n" in
      let loop = signature ^ "f n = g n\ng n = f n\n" in
      let marked = mark ^ signature in
      accepts (mark ^ loop);
      accepts (marked ^ "g n = f n\nf n = g n\n");
      rejects loop "termination checking failed";
      rejects ~options:"{-# OPTIONS --safe #-}\n" (mark ^ loop)
        "[SafeFlagNonTerminating]";
      rejects (marked ^ "f n = g n\n") "missing definition of g";
      rejects (marked ^ "f n = g n\ng n = true\n") "Bool !=< Nat";
      rejects
        (marked ^ "f n = g n\ng zero = zero\n")
        "incomplete pattern matching";
      rejects (marked ^ "f n = g n\ng n = _\n") "unsolved";
      rejects
        (mark ^ loop ^ "later : ℕ → ℕ\nlater n = later n\n")
        "termination checking failed for later";
      rejects
        (marked ^ "f n = g n\ng n = aux\n  where\n    aux : ℕ\n    aux = n\n")
        "NON_TERMINATING in a mutual group";
      rejects
        ("mutual\n  " ^ mark ^ "  f g : ℕ → ℕ\n  f n = g n\n  g n = f n\n")
        "unsupported: pragma NON_TERMINATING";
      let held = signature ^ "f n = zero\ng n = zero\n" in
      let proof name = "bad : " ^ name ^ " 0 ≡ 0\nbad = refl\n" in
      accepts (held ^ proof "g");
      accepts (mark ^ held ^ "same : g 0 ≡ g 0\nsame = refl\n");
      rejects (mark ^ held ^ proof "f") "!=<";
      rejects (mark ^ held ^ proof "g") "!=<";
      rejects (mark ^ held ^ "bad : f 0 ≡ g 0\nbad = refl\n") "!=<";
      let modules =
        [ ("Held", "module Held where\n" ^ prelude ^ mark ^ held) ]
      in
      rejects ~modules ("open import Held using (g)\n" ^ proof "g") "!=<");
  it
    "should use projection eligibility from the defining module during lossy \
     comparison" (fun () ->
      let tags ?(pragma = "") flags =
        [
          ( "Tags",
            "{-# OPTIONS --safe " ^ flags ^ " #-}\n"
            ^ {|module Tags where
open import Agda.Builtin.Nat
data Tag (A : Set) : Set where
  c d : Nat → Tag A
value : {A : Set} → Tag A → Nat
value (c n) = n
value (d n) = n
|}
            ^ pragma );
        ]
      in
      let check =
        {|module Test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Tags
test : value {Nat} (c 5) ≡ value {Nat} _
test = refl
|}
      in
      let options = "{-# OPTIONS --safe --lossy-unification #-}\n" in
      accepts ~bare:true ~options ~modules:(tags "--no-projection-like") check;
      accepts ~bare:true ~options
        ~modules:(tags ~pragma:"{-# NOT_PROJECTION_LIKE value #-}\n" "")
        check;
      rejects ~bare:true ~modules:(tags "")
        ~options:
          "{-# OPTIONS --safe --lossy-unification --no-projection-like #-}\n"
        check "unsolved");
  it "should retain the principal argument of a copied projection" (fun () ->
      let options = "{-# OPTIONS --safe --lossy-unification #-}\n" in
      let source ?(pragma = "") copy name =
        {|open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data Tag (A : Set) : Set where
  c d : Nat → Tag A
module M (A : Set) where
  value : Tag A → Nat
  value (c n) = n
  value (d n) = n
|}
        ^ pragma ^ copy ^ "\ntest : " ^ name ^ " (c 5) ≡ " ^ name
        ^ " _\ntest = refl\n"
      in
      let copy = "module N = M Nat" in
      rejects ~bare:true ~options (source copy "N.value") "unsolved";
      rejects ~bare:true ~options
        (source "module N (X : Set) = M X" "N.value Nat")
        "unsolved";
      accepts ~bare:true ~options
        (source ~pragma:"  {-# NOT_PROJECTION_LIKE value #-}\n" copy "N.value");
      accepts ~bare:true ~options
        (source "value' : Tag Nat → Nat\nvalue' = M.value Nat" "value'"));
  it "should mark a function as never projection-like" (fun () ->
      let header =
        "module test where\n\
         open import Agda.Builtin.Nat\n\
         open import Agda.Builtin.Bool\n"
      in
      let fatal body fragment =
        rejects ~bare:true ~options:"{-# OPTIONS --warning=error #-}\n"
          (header ^ body) fragment
      in
      let get =
        "record P (n : Nat) : Set where\n\
        \  field the-bool : Bool\n\
         get : (n : Nat) ⦃ p : P n ⦄ → Bool\n\
         get _ ⦃ p ⦄ = P.the-bool p\n"
      in
      accepts ~bare:true (header ^ get ^ "{-# NOT_PROJECTION_LIKE get #-}\n");
      fatal
        ("{-# NOT_PROJECTION_LIKE get #-}\n" ^ get)
        "[NotInScope] Not in scope: get";
      fatal "postulate A : Set\n{-# NOT_PROJECTION_LIKE A #-}\n"
        "[UselessPragma] NOT_PROJECTION_LIKE directive only applies to \
         functions";
      fatal "{-# NOT_PROJECTION_LIKE zero #-}\n"
        "[PragmaExpectsUnambiguousProjectionOrFunction] Target of \
         NOT_PROJECTION_LIKE pragma should be a function or projection";
      fatal "f : Nat → Nat\nf n = n\n  where\n  {-# NOT_PROJECTION_LIKE n #-}\n"
        "[PragmaExpectsUnambiguousProjectionOrFunction]";
      rejects ~bare:true
        (header ^ get ^ "{-# NOT_PROJECTION_LIKE P.the-bool #-}\n")
        "unsupported: NOT_PROJECTION_LIKE for P.the-bool";
      rejects ~bare:true
        (header ^ get ^ "open P\n{-# NOT_PROJECTION_LIKE the-bool #-}\n")
        "unsupported: NOT_PROJECTION_LIKE for a record projection";
      (* A copy of the function is not projection-like either. *)
      accepts ~bare:true
        (header
       ^ "module M (n : Nat) where\n\
         \  f : Nat\n\
         \  f = n\n\
         \  {-# NOT_PROJECTION_LIKE f #-}\n\
          module N = M 0\n"));
  it "should ensure that natural literals need a natural number type" (fun () ->
      accepts ~bare:true (nat ^ equality ^ "a : s (s z) ≡ 2\na = refl\n");
      rejects ~bare:true
        "data U : Set where\n  u : U\n{-# BUILTIN NATURAL U #-}\n"
        "NATURAL needs exactly two constructors";
      rejects ~bare:true
        "data P : Set where\n  a b : P\n{-# BUILTIN NATURAL P #-}\n"
        "NATURAL needs zero and successor constructors";
      (* The successor must take a number, not something else. *)
      rejects ~bare:true
        "data U : Set where\n\
        \  u : U\n\
         data W : Set where\n\
        \  z : W\n\
        \  s : U → W\n\
         {-# BUILTIN NATURAL W #-}\n"
        "NATURAL needs zero and successor constructors";
      rejects ~bare:true "{-# BUILTIN NATURAL Missing #-}\n"
        "expected a datatype");
  it "should reject a LIST constructor that cannot contain a list tail"
    (fun () ->
      rejects ~bare:true
        {|open import Agda.Primitive using (Level)
data Bad {a : Level} (A : Set a) : Set a where
  nil : Bad A
  cons : A → A → Bad A
{-# BUILTIN LIST Bad #-}
|}
        "LIST needs [] : List A and _∷_ : A → List A → List A");
  it "should give LIST and MAYBE their constructors by number of fields"
    (fun () ->
      accepts ~bare:true
        "data L (A : Set) : Set where\n\
        \  cons : A → L A → L A\n\
        \  nil : L A\n\
         {-# BUILTIN LIST L #-}\n\
         data M (A : Set) : Set where\n\
        \  just : A → M A\n\
        \  nothing : M A\n\
         {-# BUILTIN MAYBE M #-}\n";
      rejects ~bare:true
        "data L (A : Set) : Set where\n  nil : L A\n{-# BUILTIN LIST L #-}\n"
        "LIST needs exactly two constructors";
      rejects ~bare:true
        "data M (A : Set) : Set₁ where\n\
        \  just : A → M A\n\
        \  nothing : M A\n\
         {-# BUILTIN MAYBE M #-}\n"
        "MAYBE needs nothing : Maybe A and just : A → Maybe A";
      let declarations =
        {|primitive
  primCharType : Set
  primStringType : Set
{-# BUILTIN CHAR primCharType #-}
{-# BUILTIN STRING primStringType #-}
data L (A : Set) : Set where
  nil : L A
  cons : A → L A → L A
{-# BUILTIN LIST L #-}
primitive
  primStringToList : primStringType → L |}
      in
      accepts ~bare:true (declarations ^ "primCharType\n");
      rejects ~bare:true
        (declarations ^ "primStringType\n")
        "does not have the type of the primitive");
  it "should resolve obsolete builtin names without changing the binding"
    (fun () ->
      List.iter
        (fun (old, owner) ->
          let source = nat ^ "{-# BUILTIN " ^ old ^ " s #-}\n" in
          accepts ~bare:true source;
          accepts ~bare:true ~options:"{-# OPTIONS -WnoOldBuiltin #-}\n" source;
          rejects ~bare:true ~options:"{-# OPTIONS --warning=error #-}\n" source
            ("[OldBuiltin] Builtin " ^ old
           ^ " no longer exists. It is now bound by BUILTIN " ^ owner))
        [
          ("REFL", "EQUALITY");
          ("ZERO", "NATURAL");
          ("SUC", "NATURAL");
          ("NIL", "LIST");
          ("CONS", "LIST");
        ];
      accepts ~bare:true
        (nat ^ "{-# BUILTIN ZERO s #-}\n" ^ equality
       ^ "{-# BUILTIN EQUALITY _≡_ #-}\n\
          {-# BUILTIN REFL s #-}\n\
          proof : 0 ≡ z\n\
          proof = refl\n");
      rejects ~bare:true "{-# BUILTIN REFL missing #-}\n"
        "not in scope: missing";
      rejects ~bare:true
        "data T : Set where\n  c : T\n{-# BUILTIN ZERO c #-}\nx : T\nx = 0\n"
        "natural literals need the NATURAL builtin");
  it "should bind each builtin once among a module and its imports" (fun () ->
      let rebind = "data N : Set where\n  z : N\n  s : N → N\n" in
      rejects ~bare:true
        ("open import Agda.Builtin.Nat\n" ^ rebind
       ^ "{-# BUILTIN NATURAL N #-}\n")
        "duplicate binding for builtin NATURAL";
      rejects ~bare:true
        (rebind ^ "{-# BUILTIN NATURAL N #-}\nopen import Agda.Builtin.Nat\n")
        "duplicate binding for builtin NATURAL through the import of \
         Agda.Builtin.Nat";
      rejects ~bare:true
        (nat ^ "{-# BUILTIN NATURAL N #-}\n")
        "duplicate binding for builtin NATURAL";
      rejects ~bare:true
        "open import Agda.Builtin.Nat\n\
         data B : Set where\n\
        \  yes no : B\n\
         {-# BUILTIN BOOL B #-}\n"
        "duplicate binding for builtin BOOL";
      rejects ~bare:true
        "open import Agda.Builtin.Equality\n\
         data _≣_ {a} {A : Set a} (x : A) : A → Set a where\n\
        \  same : x ≣ x\n\
         {-# BUILTIN EQUALITY _≣_ #-}\n"
        "duplicate binding for builtin EQUALITY";
      rejects
        "plus : ℕ → ℕ → ℕ\n\
         plus zero n = n\n\
         plus (suc m) n = suc (plus m n)\n\
         {-# BUILTIN NATPLUS plus #-}\n"
        "duplicate binding for builtin NATPLUS";
      rejects ~bare:true
        "open import Agda.Builtin.FromNat\n\
         open import Agda.Builtin.Nat\n\
         from : Nat → Nat\n\
         from n = n\n\
         {-# BUILTIN FROMNAT from #-}\n"
        "duplicate binding for builtin FROMNAT";
      (* Two imports that bind a builtin differently cannot both be used. *)
      let modules =
        [
          ("Own", "module Own where\n" ^ rebind ^ "{-# BUILTIN NATURAL N #-}\n");
        ]
      in
      rejects ~bare:true ~modules "import Own\nopen import Agda.Builtin.Nat\n"
        "duplicate binding for builtin NATURAL through the import of \
         Agda.Builtin.Nat";
      (* Importing the same binding twice is not a second binding. *)
      accepts ~bare:true
        "open import Agda.Builtin.Nat\n\
         open import Agda.Builtin.Char\n\
         open import Agda.Builtin.String\n");
  it "should bind each builtin once among the modules a session checks"
    (fun () ->
      let modules =
        [
          ( "Own",
            "module Own where\n\
             data N : Set where\n\
            \  suc : N → N\n\
            \  zero : N\n\
             {-# BUILTIN NATURAL N #-}\n" );
          ("Uses", "module Uses where\nopen import Agda.Builtin.Nat\ntwo = 2\n");
          ("Numeral", "module Numeral where\nthree = 3\n");
          ( "Converter",
            "module Converter where\n\
             open import Agda.Builtin.Nat\n\
             from : Nat → Nat\n\
             from n = n\n\
             {-# BUILTIN FROMNAT from #-}\n" );
          ( "Other_converter",
            "module Other_converter where\n\
             open import Agda.Builtin.Nat\n\
             other : Nat → Nat\n\
             other n = n\n\
             {-# BUILTIN FROMNAT other #-}\n" );
        ]
      in
      (* Neither module imports the other, but the second one checked sees
         the binding of the first, as in Agda. *)
      rejects ~bare:true ~modules "import Uses\nimport Own\n"
        "duplicate binding for builtin NATURAL";
      rejects ~bare:true ~modules "import Converter\nimport Other_converter\n"
        "duplicate binding for builtin FROMNAT";
      (* Agda's own modules are precompiled: Agda reports their binding where
         they are imported. *)
      rejects ~bare:true ~modules "import Own\nimport Uses\n"
        "duplicate binding for builtin NATURAL through the import of \
         Agda.Builtin.Nat";
      (* A numeral in a module that binds no NATURAL is one of the session's. *)
      accepts ~bare:true ~modules
        "open import Agda.Builtin.Equality\n\
         open import Own\n\
         import Numeral\n\
         three : Numeral.three ≡ suc (suc (suc zero))\n\
         three = refl\n";
      rejects ~bare:true ~modules "import Numeral\nimport Own\n"
        "natural literals need the NATURAL builtin");
  (* Conformance with LiteralViews in interface.agda (record 0483):
     `imports-agree` and `session-resolves` say that a numeral read in an
     importing module, or in the root, means what it meant in the module
     that brought the binding. Pinned Agda 2.8.0 accepts the same root. *)
  it "should read numerals through an import as the literal view model"
    (fun () ->
      let modules =
        [
          ( "Own",
            "module Own where\n\
             data N : Set where\n\
            \  suc : N → N\n\
            \  zero : N\n\
             {-# BUILTIN NATURAL N #-}\n" );
          ( "Importer",
            "module Importer where\nopen import Own\ntwo : N\ntwo = 2\n" );
        ]
      in
      accepts ~bare:true ~modules
        "open import Agda.Builtin.Equality\n\
         open import Own\n\
         import Importer\n\
         four = 4\n\
         two : Importer.two ≡ suc (suc zero)\n\
         two = refl\n\
         same : four ≡ suc (suc Importer.two)\n\
         same = refl\n");
  it "should ensure that an arithmetic builtin must satisfy its equations"
    (fun () ->
      let plus = "_+_ : N → N → N\nz + n = n\ns m + n = s (m + n)\n" in
      accepts ~bare:true
        (nat ^ equality ^ plus
       ^ "{-# BUILTIN NATPLUS _+_ #-}\na : (20 + 22) ≡ 42\na = refl\n");
      (* Any other function would make literals compute differently from clauses. *)
      rejects ~bare:true
        (nat ^ "bad : N → N → N\nbad m n = z\n{-# BUILTIN NATPLUS bad #-}\n")
        "does not satisfy the defining equations";
      rejects ~bare:true
        (nat
       ^ "bad : N → N → N\n\
          bad z n = n\n\
          bad (s m) n = bad m n\n\
          {-# BUILTIN NATPLUS bad #-}\n")
        "does not satisfy the defining equations";
      rejects ~bare:true
        (nat ^ "one : N → N\none n = n\n{-# BUILTIN NATPLUS one #-}\n")
        "does not have the type of the builtin";
      rejects ~bare:true
        (nat ^ plus
       ^ "{-# BUILTIN NATPLUS _+_ #-}\n{-# BUILTIN NATTIMES _+_ #-}\n")
        "does not satisfy the defining equations";
      rejects ~bare:true
        (nat
       ^ "_*_ : N → N → N\n\
          z * n = z\n\
          s m * n = n\n\
          {-# BUILTIN NATTIMES _*_ #-}\n")
        "needs the builtin NATPLUS first";
      rejects ~bare:true
        ("data N : Set where\n  z : N\n  s : N → N\n" ^ plus
       ^ "{-# BUILTIN NATPLUS _+_ #-}\n")
        "needs the builtin NATURAL first");
  it "should accept either recursion argument and summand order for arithmetic"
    (fun () ->
      let plus =
        {|_+_ : N → N → N
m + z = m
m + s n = s (m + n)
{-# BUILTIN NATPLUS _+_ #-}
|}
      in
      let check_times clauses =
        accepts ~bare:true
          (nat ^ equality ^ plus ^ "_*_ : N → N → N\n" ^ clauses
         ^ "{-# BUILTIN NATTIMES _*_ #-}\na : (6 * 7) ≡ 42\na = refl\n")
      in
      check_times "z * n = z\ns m * n = (m * n) + n\n";
      check_times "m * z = z\nm * s n = m + (m * n)\n";
      check_times "m * z = z\nm * s n = (m * n) + m\n";
      rejects ~bare:true
        (nat ^ plus
       ^ {|bad : N → N → N
bad m z = z
bad m (s n) = bad m n + n
{-# BUILTIN NATTIMES bad #-}
|}
        )
        "does not satisfy the defining equations");
  it "should reject subtraction that misses a defining equation" (fun () ->
      (* Agda reports [1 != 0] for both. *)
      rejects ~bare:true
        (nat
       ^ "_-_ : N → N → N\n\
          z - m = s z\n\
          s n - z = s n\n\
          s n - s m = n - m\n\
          {-# BUILTIN NATMINUS _-_ #-}\n")
        "does not satisfy the defining equations";
      rejects ~bare:true
        (nat
       ^ "_-_ : N → N → N\n\
          n - z = n\n\
          z - s m = s z\n\
          s n - s m = n - m\n\
          {-# BUILTIN NATMINUS _-_ #-}\n")
        "does not satisfy the defining equations");
  it "should accept subtraction that matches the first argument first"
    (fun () ->
      accepts ~bare:true
        (nat ^ equality
       ^ {|_∸_ : N → N → N
z ∸ n = z
s m ∸ z = s m
s m ∸ s n = m ∸ n
{-# BUILTIN NATMINUS _∸_ #-}
a : (7 ∸ 2) ≡ 5
a = refl
b : (2 ∸ 7) ≡ 0
b = refl
|}
        );
      rejects ~bare:true
        (nat
       ^ {|bad : N → N → N
bad z n = z
bad (s m) z = m
bad (s m) (s n) = bad m n
{-# BUILTIN NATMINUS bad #-}
|}
        )
        "does not satisfy the defining equations");
  it "should ensure that division helpers are verified like the other builtins"
    (fun () ->
      let div =
        "div-helper : N → N → N → N → N\n\
         div-helper k m z j = k\n\
         div-helper k m (s n) z = div-helper (s k) m n m\n\
         div-helper k m (s n) (s j) = div-helper k m n j\n"
      in
      accepts ~bare:true
        (nat ^ equality ^ div
       ^ "{-# BUILTIN NATDIVSUCAUX div-helper #-}\n\
          a : div-helper 0 2 17 2 ≡ 5\n\
          a = refl\n");
      (* A function that ignores its arguments would disagree with the kernel's
     division on literals. *)
      rejects ~bare:true
        (nat
       ^ "bad : N → N → N → N → N\n\
          bad k m n j = z\n\
          {-# BUILTIN NATDIVSUCAUX bad #-}\n")
        "does not satisfy the defining equations";
      rejects ~bare:true
        (nat ^ div ^ "{-# BUILTIN NATMODSUCAUX div-helper #-}\n")
        "does not satisfy the defining equations";
      rejects ~bare:true
        (nat
       ^ "two : N → N → N\ntwo m n = n\n{-# BUILTIN NATDIVSUCAUX two #-}\n")
        "does not have the type of the builtin");
  it "should ensure that comparisons need the booleans" (fun () ->
      let equal =
        "_==_ : N → N → B\nz == z = tt\ns m == s n = m == n\n_ == _ = ff\n"
      in
      accepts ~bare:true
        (nat ^ bool ^ equality ^ equal
       ^ "{-# BUILTIN NATEQUALS _==_ #-}\n\
          a : (7 == 7) ≡ tt\n\
          a = refl\n\
          b : (7 == 8) ≡ ff\n\
          b = refl\n");
      rejects ~bare:true
        (nat ^ bool ^ equal ^ "{-# BUILTIN NATLESS _==_ #-}\n")
        "does not satisfy the defining equations";
      (* Each defining equation is checked, as Agda also rejects these. *)
      let comparison name clauses =
        rejects ~bare:true
          (nat ^ bool ^ "f : N → N → B\n" ^ clauses ^ "{-# BUILTIN " ^ name
         ^ " f #-}\n")
          "does not satisfy the defining equations"
      in
      comparison "NATEQUALS"
        "f z z = ff\nf z (s n) = ff\nf (s m) z = ff\nf (s m) (s n) = f m n\n";
      comparison "NATEQUALS"
        "f z z = tt\nf z (s n) = tt\nf (s m) z = ff\nf (s m) (s n) = f m n\n";
      comparison "NATEQUALS"
        "f z z = tt\nf z (s n) = ff\nf (s m) z = tt\nf (s m) (s n) = f m n\n";
      comparison "NATLESS"
        "f z z = ff\nf z (s n) = tt\nf (s m) z = tt\nf (s m) (s n) = f m n\n";
      comparison "NATLESS"
        "f z z = ff\nf z (s n) = ff\nf (s m) z = ff\nf (s m) (s n) = f m n\n";
      rejects ~bare:true
        "data B : Set where\n  a b c : B\n{-# BUILTIN BOOL B #-}\n"
        "BOOL needs exactly two constructors";
      rejects ~bare:true
        "data B : Set₁ where\n  a b : B\n{-# BUILTIN BOOL B #-}\n"
        "BOOL needs exactly two constant constructors in Set";
      rejects ~bare:true
        "data B : Set where\n\
        \  ff tt : B\n\
         {-# BUILTIN BOOL B #-}\n\
         {-# BUILTIN TRUE tt #-}\n\
         {-# BUILTIN FALSE tt #-}\n"
        "TRUE and FALSE need different constructors";
      rejects ~bare:true
        "data B : Set where\n\
        \  ff tt : B\n\
         data C : Set where\n\
        \  c : C\n\
         {-# BUILTIN BOOL B #-}\n\
         {-# BUILTIN TRUE c #-}\n"
        "TRUE needs a constructor of BOOL");
  it "should check the telescope and reduction rule of strict primitives"
    (fun () ->
      let safe = "{-# OPTIONS --safe #-}\n" in
      accepts ~options:safe
        {|
open import Agda.Builtin.Strict

closed : primForce 2 suc ≡ 3
closed = refl

lemma : ∀ (x : ℕ) → primForce x suc ≡ suc x
lemma x = primForceLemma x suc
|};
      rejects ~options:safe
        {|
open import Agda.Builtin.Strict

neutral : ∀ (x : ℕ) → primForce x suc ≡ suc x
neutral x = refl
|}
        "!=";
      rejects ~options:safe "primitive\n  bogus : ℕ\n"
        "unsupported: primitive bogus";
      rejects ~options:safe "primitive\n  primForce : ℕ\n"
        "primForce does not have the type of the primitive";
      rejects "postulate\n  primForce : ℕ\nprimitive\n  primForceLemma : ℕ\n"
        "primForceLemma needs primForce in scope";
      rejects ~options:safe
        ("open import Agda.Primitive using (Level)\n"
       ^ "primitive\n  primForce : "
       ^ "∀ {a b : Level} {A : Set a} (B : A → Set b) (x : A) → ((y : A) → B \
          y) → B x\n")
        "primForce does not have the type of the primitive";
      rejects ~options:safe
        ("open import Agda.Primitive using (Level)\n"
       ^ "primitive\n  primForce : " ^ strict_type ^ "\n  primForceLemma : "
       ^ strict_type ^ "\n")
        "primForceLemma does not have the type of the primitive";
      rejects ~options:safe
        "module Inside (X : Set) where\n  primitive\n    primForce : X\n"
        "primitive declarations in a parameterized context";
      rejects ~options:safe "primitive\n  primForce = 1\n"
        "only explicit relevant type signatures can declare primitives");
  it "should require an identity constructor for the strict lemma" (fun () ->
      let force =
        "open import Agda.Primitive using (Level)\nprimitive\n  primForce : "
        ^ strict_type ^ "\n"
      in
      let equality =
        "data Eq {a : Level} {A : Set a} (x : A) : A → Set a where\n"
      in
      let lemma =
        {|
{-# BUILTIN EQUALITY Eq #-}
primitive
  primForceLemma : ∀ {a b : Level} {A : Set a} {B : A → Set b}
    (x : A) (f : (y : A) → B y) → Eq (primForce x f) (f x)
|}
      in
      accepts ~bare:true (force ^ equality ^ "  same : Eq x x\n" ^ lemma);
      rejects ~bare:true
        (force ^ equality ^ "  fake : (y : A) → Eq x y\n" ^ lemma)
        "wrong type of constructor of EQUALITY");
  it "should check that a builtin names the required sort of definition"
    (fun () ->
      let reject source pragma message =
        rejects ~bare:true
          (source ^ "\n{-# BUILTIN " ^ pragma ^ " #-}\n")
          message
      in
      reject nat "NATPLUS missing" "not in scope: missing";
      reject
        (nat ^ "postulate add : N → N → N\n")
        "NATPLUS add" "this builtin must be a defined function";
      reject bool "TRUE B" "expected a constructor: B";
      reject nat "CHAR Missing" "expected a type: Missing";
      reject nat "CHAR N" "CHAR needs its primitive type";
      reject nat "WORD64 N" "WORD64 needs its primitive type";
      reject nat "FROMNAT z" "expected a defined name: z";
      rejects ~bare:true
        (nat
       ^ "module Convert (n : N) where\n\
         \  conv : N\n\
         \  conv = n\n\
         \  {-# BUILTIN FROMNAT conv #-}\n")
        "a literal converter with module parameters");
  it "should check the universe and shape of each datatype builtin" (fun () ->
      rejects ~bare:true
        "data N : Set₁ where\n  z : N\n  s : N → N\n{-# BUILTIN NATURAL N #-}\n"
        "NATURAL needs zero and successor constructors of a datatype in Set";
      rejects ~bare:true
        "data T : Set where\n  tt : T\n{-# BUILTIN UNIT T #-}\n"
        "UNIT needs a record type in Set with no fields";
      accepts ~bare:true
        "record T : Set where\n  constructor tt\n{-# BUILTIN UNIT T #-}\n";
      rejects ~bare:true
        "record P (A : Set) (B : A → Set) : Set where\n\
        \  constructor _,_\n\
        \  field\n\
        \    fst : A\n\
        \    snd : B fst\n\
         {-# BUILTIN SIGMA P #-}\n"
        "SIGMA needs a record type with two fields";
      (* Agda 2.8.0: "Builtin SIGMA must be a record type with two fields". *)
      let sigma declaration fields =
        "open import Agda.Primitive\n" ^ declaration
        ^ " Σ {a b} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where\n" ^ fields
        ^ "{-# BUILTIN SIGMA Σ #-}\n"
      in
      rejects ~bare:true
        (sigma "data" "  _,_ : (x : A) → B x → Σ A B\n")
        "SIGMA needs a record type with two fields";
      rejects ~bare:true
        (sigma "record" "  constructor _,_\n  field fst : A\n")
        "SIGMA needs a record type with two fields";
      accepts ~bare:true
        (sigma "record"
           "  constructor _,_\n  field\n    fst : A\n    snd : B fst\n");
      List.iter
        (fun builtin ->
          let pragma = "{-# BUILTIN " ^ builtin ^ " C #-}\n" in
          accepts ~bare:true ("postulate C : Set\n" ^ pragma);
          rejects ~bare:true
            ("postulate C : Set₁\n" ^ pragma)
            "needs a postulate of type Set";
          rejects ~bare:true
            ("postulate C : Set\nmodule _ (A : Set) where\n  " ^ pragma)
            "cannot appear inside a bound context")
        [ "CHAR"; "STRING"; "WORD64" ];
      (* A small equality works for rewrite but does not change the
         required type of a built-in primitive. *)
      let relation =
        "data _≡_ {A : Set} (x : A) : A → Set where\n\
        \  refl : x ≡ x\n\
         {-# BUILTIN EQUALITY _≡_ #-}\n"
      in
      accepts ~bare:true
        (relation
       ^ "data B : Set where\n\
         \  t : B\n\
          same : (b : B) → b ≡ t → B\n\
          same b p rewrite p = t\n");
      rejects ~bare:true
        (relation
       ^ "primitive primEraseEquality : ∀ {A : Set} {x y : A} → x ≡ y → x ≡ y\n"
        )
        "needs the standard equality type";
      rejects ~bare:true
        {|
data _≡_ {A : Set} (x : A) : A → Set₁ where
  refl : x ≡ x
{-# BUILTIN EQUALITY _≡_ #-}
data B : Set where
  t : B
same : (b : B) → b ≡ t → B
same b p rewrite p = t
|}
        "unsupported: an EQUALITY builtin other than";
      rejects ~bare:true
        "data Always {A : Set} (x : A) : A → Set where\n\
        \  always : (y : A) → Always x y\n\
         {-# BUILTIN EQUALITY Always #-}\n"
        "wrong type of constructor of EQUALITY");
  it "should check constructor roles independently of declaration order"
    (fun () ->
      accepts ~bare:true
        "data N : Set where\n\
        \  s : N → N\n\
        \  z : N\n\
         {-# BUILTIN NATURAL N #-}\n\
         two : N\n\
         two = 2\n";
      rejects ~bare:true
        "data N : Set where\n  a b : N → N\n{-# BUILTIN NATURAL N #-}\n"
        "NATURAL needs zero and successor constructors";
      rejects ~bare:true
        "data NatShape (A : Set) : Set where\n\
        \  z : NatShape A\n\
        \  s : NatShape A → NatShape A\n\
         {-# BUILTIN NATURAL NatShape #-}\n"
        "NATURAL needs zero and successor constructors");
  it "should check the conversion signatures of machine words" (fun () ->
      let safe = "{-# OPTIONS --safe #-}\n" in
      let open_word = "open import Agda.Builtin.Word using (Word64)\n" in
      rejects ~options:safe
        (open_word ^ "primitive primWord64ToNat : ℕ → ℕ\n")
        "primWord64ToNat does not have the type of the primitive";
      rejects ~options:safe
        (open_word ^ "primitive primWord64FromNat : Word64 → ℕ\n")
        "primWord64FromNat does not have the type of the primitive");
  it
    "should admit word injectivity only with its checked conversion and \
     identity type" (fun () ->
      let safe = "{-# OPTIONS --safe --without-K #-}\n" in
      let proof =
        {|
primitive
  primWord64ToNatInjective :
    ∀ a b → primWord64ToNat a ≡ primWord64ToNat b → a ≡ b
|}
      in
      let imports =
        "open import Agda.Builtin.Word\nopen import Agda.Builtin.Equality\n"
      in
      let accepts_source source = accepts ~options:safe ~bare:true source in
      let rejects_source source message =
        rejects ~options:safe ~bare:true source message
      in
      accepts_source (imports ^ proof);
      accepts_source
        {|
open import Agda.Builtin.Word renaming (primWord64ToNat to toℕ)
open import Agda.Builtin.Equality
primitive
  primWord64ToNatInjective : ∀ a b → toℕ a ≡ toℕ b → a ≡ b
|};
      rejects_source
        (imports ^ proof
       ^ {|
unfinished : (w : Word64) → w ≡ w
unfinished w = primWord64ToNatInjective w w ?
|}
        )
        "unsolved goal";
      rejects_source
        (imports ^ "primitive primWord64ToNatInjective : Word64 → Word64\n")
        "primWord64ToNatInjective does not have the type of the primitive";
      rejects_source
        ({|
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
primitive primWord64Type : Set
Word64 = primWord64Type
{-# BUILTIN WORD64 Word64 #-}
primWord64ToNat : Word64 → Nat
primWord64ToNat _ = 0
|}
       ^ proof)
        "primWord64ToNatInjective needs the checked Word64 conversion";
      rejects_source
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Word
data Eq {A : Set} (x : A) : A → Set where
  same : Eq x x
{-# BUILTIN EQUALITY Eq #-}
primitive primWord64ToNatInjective : Set
|}
        "primWord64ToNatInjective needs the standard equality type");
  it "should keep word injectivity stuck on neutral proofs" (fun () ->
      rejects ~options:"{-# OPTIONS --safe --without-K #-}\n" ~bare:true
        {|
open import Agda.Builtin.Word
open import Agda.Builtin.Word.Properties
open import Agda.Builtin.Equality
neutral : (w : Word64) (p : primWord64ToNat w ≡ primWord64ToNat w) →
  primWord64ToNatInjective w w p ≡ refl
neutral w p = refl
|}
        "!=<");
  it "should validate character injectivity against its registered conversion"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      accepts ~options ~bare:true
        {|
open import Agda.Builtin.Char renaming (primCharToNat to code)
open import Agda.Builtin.Equality
primitive
  primCharToNatInjective : ∀ a b → code a ≡ code b → a ≡ b
|};
      rejects ~options ~bare:true
        {|
open import Agda.Builtin.Char
open import Agda.Builtin.Equality
primitive primCharToNatInjective : Char → Char
|}
        "primCharToNatInjective does not have the type of the primitive";
      rejects ~options ~bare:true
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Word using ()
open import Agda.Builtin.Equality
primitive primCharType : Set
Char = primCharType
{-# BUILTIN CHAR Char #-}
primCharToNat : Char → Nat
primCharToNat _ = 0
primitive
  primCharToNatInjective : ∀ a b → primCharToNat a ≡ primCharToNat b → a ≡ b
|}
        "primCharToNatInjective needs the checked Char conversion");
  it "should validate the injectivity of float, metavariable, and name codes"
    (fun () ->
      (* Agda 2.8.0 accepts the same file. *)
      accepts ~options:"{-# OPTIONS --safe --without-K #-}\n" ~bare:true
        {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection
open import Agda.Builtin.Reflection.Properties
open import Agda.Builtin.Float
open import Agda.Builtin.Float.Properties
nameInj : (a b : Name) → primQNameToWord64s a ≡ primQNameToWord64s b → a ≡ b
nameInj = primQNameToWord64sInjective
same : primQNameToWord64sInjective (quote Name) (quote Name) refl ≡ refl
same = refl
metaInj : (a b : Meta) → primMetaToNat a ≡ primMetaToNat b → a ≡ b
metaInj = primMetaToNatInjective
floatInj : (a b : Float) → primFloatToWord64 a ≡ primFloatToWord64 b → a ≡ b
floatInj = primFloatToWord64Injective
|};
      rejects ~bare:true
        {|
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
primitive primFloatToWord64Injective : Float → Float
|}
        "primFloatToWord64Injective does not have the type of the primitive";
      rejects ~bare:true
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection hiding (primMetaToNat)
primMetaToNat : Meta → Nat
primMetaToNat _ = 0
primitive
  primMetaToNatInjective : ∀ a b → primMetaToNat a ≡ primMetaToNat b → a ≡ b
|}
        "primMetaToNatInjective does not have the type of the primitive");
  it "should keep character injectivity stuck on neutral proofs" (fun () ->
      rejects ~options:"{-# OPTIONS --safe --without-K #-}\n" ~bare:true
        {|
open import Agda.Builtin.Char
open import Agda.Builtin.Char.Properties
open import Agda.Builtin.Equality
neutral : (c : Char) (p : primCharToNat c ≡ primCharToNat c) →
  primCharToNatInjective c c p ≡ refl
neutral c p = refl
|}
        "!=<");
  it "should infer a character through a conversion with a neutral tail"
    (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let prefix =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Char
open import Agda.Builtin.List
open import Agda.Builtin.String
replicate : Nat → Char → List Char
replicate zero _ = []
replicate (suc n) c = c ∷ replicate n c
len : List Char → Nat
len [] = zero
len (_ ∷ xs) = suc (len xs)
f : Nat → Char → Nat
f n c = len (primStringToList (primStringFromList (replicate n c)))

ok : (law : ∀ n {c} → f n c ≡ n) → ∀ (n : Nat) →
|}
      in
      let check = prefix ^ "  f (suc n) ' ' ≡ suc n\nok law n = law (suc n)" in
      accepts ~options ~bare:true (check ^ "\n");
      rejects ~options ~bare:true (check ^ " {'x'}\n") "!=<";
      accepts ~options ~bare:true
        (prefix
       ^ "  f (suc (suc n)) ' ' ≡ suc (suc n)\nok law n = law (suc (suc n))\n");
      rejects ~options ~bare:true
        (prefix ^ "  f zero ' ' ≡ zero\nok law n = law zero\n")
        "unsolved metavariable");
  it "should validate each string injectivity proof against its conversion"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      accepts ~options ~bare:true
        {|
open import Agda.Builtin.String
  renaming (primStringToList to list; primStringFromList to text)
open import Agda.Builtin.Equality

primitive
  primStringToListInjective : ∀ a b → list a ≡ list b → a ≡ b
  primStringFromListInjective : ∀ a b → text a ≡ text b → a ≡ b
|};
      let custom_string =
        {|
open import Agda.Builtin.Char
open import Agda.Builtin.List
open import Agda.Builtin.Equality

primitive primStringType : Set
String : Set
String = primStringType
{-# BUILTIN STRING String #-}
|}
      in
      rejects ~options ~bare:true
        (custom_string
       ^ {|
primitive primStringFromList : List Char → String
primStringToList : String → List Char
primStringToList _ = []
primitive
  primStringToListInjective :
    ∀ a b → primStringToList a ≡ primStringToList b → a ≡ b
|}
        )
        "primStringToListInjective needs the checked String-to-List conversion";
      rejects ~options ~bare:true
        (custom_string
       ^ {|
primitive primStringToList : String → List Char
primStringFromList : List Char → String
primStringFromList _ = ""
primitive
  primStringFromListInjective :
    ∀ a b → primStringFromList a ≡ primStringFromList b → a ≡ b
|}
        )
        "primStringFromListInjective needs the checked List-to-String \
         conversion";
      rejects ~options ~bare:true
        {|
open import Agda.Builtin.String
open import Agda.Builtin.Equality
primitive primStringToListInjective : (s : String) → s ≡ s
|}
        "primStringToListInjective does not have the type of the primitive");
  it "should keep both string conversion proofs stuck on neutral evidence"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let imports =
        {|
open import Agda.Builtin.Char
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.String
open import Agda.Builtin.String.Properties
|}
      in
      rejects ~options ~bare:true
        (imports
       ^ {|
neutral : (s : String) (p : primStringToList s ≡ primStringToList s) →
  primStringToListInjective s s p ≡ refl
neutral s p = refl
|}
        )
        "!=<";
      rejects ~options ~bare:true
        (imports
       ^ {|
neutral : (cs : List Char) (p : primStringFromList cs ≡ primStringFromList cs) →
  primStringFromListInjective cs cs p ≡ refl
neutral cs p = refl
|}
        )
        "!=<");
  it "should bind an integer type alias without assigning constructor roles"
    (fun () ->
      let source definition =
        nat
        ^ {|
data Sum (A B : Set) : Set where
  left : A → Sum A B
  right : B → Sum A B
data U : Set where
  u : U
|}
        ^ definition ^ "\n{-# BUILTIN INTEGER I #-}\n"
      in
      let alias = source "I = Sum N (Sum U N)" in
      accepts ~bare:true alias;
      List.iter
        (fun definition ->
          rejects ~bare:true (source definition) "expected a datatype")
        [
          "I = U";
          "I = N → N";
          "I = Set";
          "I : Set → Set\nI A = Sum A A";
          "abstract\n  I : Set\n  I = Sum N (Sum U N)";
          "postulate I : Set";
        ];
      rejects ~bare:true (source "I = Sum N _") "unsolved metavariable";
      rejects ~bare:true
        (alias ^ "{-# BUILTIN INTEGER I #-}\n")
        "duplicate binding for builtin INTEGER";
      rejects ~bare:true
        (alias ^ "{-# BUILTIN INTEGERNEGSUC s #-}\n")
        "INTEGERNEGSUC needs a constructor of INTEGER");
  it "should reject malformed integer and equality representations" (fun () ->
      let integer = "data I : Set where\n  pos neg : N → I\n" in
      let bind = "{-# BUILTIN INTEGER I #-}\n" in
      rejects ~bare:true
        ("data I : Set where\n  none : I\n" ^ bind)
        "INTEGER needs the NATURAL builtin";
      List.iter
        (fun definition ->
          rejects ~bare:true
            (nat ^ definition ^ bind)
            "INTEGER needs two constructors from NATURAL")
        [
          "data I (A : Set) : Set where\n  pos neg : N → I A\n";
          "data I : N → Set where\n  pos neg : (n : N) → I n\n";
          "record I : Set where\n  constructor mk\n  field n : N\n";
          "data I : Set where\n  pos : N → I\n";
          "data I : Set where\n  pos : I\n  neg : N → I\n";
        ];
      rejects ~bare:true
        (nat ^ integer ^ bind ^ "{-# BUILTIN INTEGERPOS z #-}\n")
        "INTEGERPOS needs a constructor of INTEGER";
      rejects ~bare:true
        (nat ^ integer ^ bind
       ^ "{-# BUILTIN INTEGERPOS pos #-}\n{-# BUILTIN INTEGERNEGSUC pos #-}\n")
        "INTEGERPOS and INTEGERNEGSUC need different constructors";
      List.iter
        (fun (definition, message) ->
          rejects ~bare:true
            (definition ^ "{-# BUILTIN EQUALITY E #-}\n")
            message)
        [
          ( "data E : Set where\n  refl : E\n",
            "the type of EQUALITY must be a polymorphic relation" );
          ( "data E : Set where\n  first second : E\n",
            "EQUALITY needs a datatype with exactly one constructor" );
          ( "record E {A : Set} (x y : A) : Set where\n",
            "EQUALITY must be a data type with a single constructor" );
          ( "data E {A : Set} (x : A) : A → Set where\n\
            \  same : (y : A) → E x y\n",
            "wrong type of constructor of EQUALITY" );
          ( "data E {A : Set} (x : A) : A → Set where\n  same : E x x → E x x\n",
            "wrong type of constructor of EQUALITY" );
          ( "data E {A : Set} (x : A) : A → Set where\n\
            \  same : (y : A) → E x x\n",
            "wrong type of constructor of EQUALITY" );
        ];
      (* Agda 2.8.0 also accepts an equality with both sides as indices
         and a constructor that takes the one value. *)
      accepts ~bare:true
        "data E {A : Set} : A → A → Set where\n\
        \  same : (x : A) → E x x\n\
         {-# BUILTIN EQUALITY E #-}\n");
  it "should warn as Agda about an ETA pragma that does not apply" (fun () ->
      (* Each is accepted with a warning, which --warning=error makes fatal. *)
      let warns source warning =
        accepts ~bare:true source;
        rejects ~bare:true ~options:"{-# OPTIONS --warning=error #-}\n" source
          warning
      in
      let no_record = "[UselessPragma] ETA pragma is only applicable" in
      warns "data D : Set where\n{-# ETA D #-}\n" no_record;
      warns "postulate A : Set\n{-# ETA A #-}\n" no_record;
      (* Record directives leave --warning=error undecided. *)
      accepts ~bare:true
        "record R : Set where\n  inductive\n  field x : R\n{-# ETA R #-}\n";
      warns "data D : Set where\n  c : D\n{-# ETA c #-}\n"
        "[PragmaExpectsDefinedSymbol] Target of ETA pragma";
      warns "{-# ETA Nope #-}\n" "[NotInScope] Not in scope: Nope";
      (* A coinductive record gets eta without a warning, unless it was
         declared without eta. *)
      let stream eta =
        "record S : Set where\n  coinductive" ^ eta
        ^ "\n  field s : S\n{-# ETA S #-}\n"
      in
      accepts ~bare:true ~options:"{-# OPTIONS --guardedness #-}\n" (stream "");
      (* Without eta, [eta_conflicting_pragma] in the rejected fixtures
         fails as in Agda. *)
      accepts ~bare:true ~options:"{-# OPTIONS --guardedness #-}\n"
        (stream "; no-eta-equality"));
  it "should warn as Agda about an overlap pragma without an instance"
    (fun () ->
      let warns source warning =
        accepts ~bare:true source;
        rejects ~bare:true ~options:"{-# OPTIONS --warning=error #-}\n" source
          warning
      in
      warns "{-# OVERLAPPABLE nothing #-}\n"
        "[NotInScope] Not in scope: nothing";
      warns "data D : Set where\n  c : D\n{-# OVERLAPPING c #-}\n"
        "[UselessPragma] OVERLAPPING pragma can only be applied to instances");
  it "should ensure that malformed and unknown pragmas are errors" (fun () ->
      rejects "{-# BUILTIN FROBNICATE ℕ #-}\n" "unsupported: builtin FROBNICATE";
      rejects "{-# FROBNICATE #-}\n" "unsupported: pragma FROBNICATE";
      rejects "{-# #-}\n" "empty pragma");
  it "should ignore INLINE on a name that is not a function" (fun () ->
      (* Pinned Agda warns about both and checks the module. *)
      accepts "data N : Set where\n  z : N\n{-# INLINE N #-}\n";
      accepts "{-# INLINE missing #-}\n");
  let guarded = "{-# OPTIONS --guardedness #-}\n" in
  let musical =
    "open import Agda.Builtin.Coinduction\n\
     data Coℕ : Set where\n\
    \  z : Coℕ\n\
    \  s : ∞ Coℕ → Coℕ\n"
  in
  it "should bind the musical builtins only to postulates, INFINITY first"
    (fun () ->
      (* Agda 2.8.0 reports "No binding for builtin thing INFINITY" and "The
         argument to BUILTIN INFINITY must be a postulated name". *)
      rejects ~bare:true
        "postulate\n\
        \  ∞ : ∀ {a} (A : Set a) → Set a\n\
        \  ♯_ : ∀ {a} {A : Set a} → A → ∞ A\n\
         {-# BUILTIN SHARP ♯_ #-}\n"
        "the builtin INFINITY must be bound before SHARP";
      rejects ~bare:true
        "data ∞ {a} (A : Set a) : Set a where\n{-# BUILTIN INFINITY ∞ #-}\n"
        "the builtin INFINITY must be a postulate");
  it "should ensure that ♯ suspends its argument and ♭ forces it" (fun () ->
      accepts ~options:guarded
        (musical
       ^ {|
inf : Coℕ
inf = s (♯ inf)
pred : Coℕ → Coℕ
pred z = z
pred (s n) = ♭ n
forced : ∀ {A : Set} (x : A) → ♭ (♯ x) ≡ x
forced x = refl
unfolded : pred inf ≡ inf
unfolded = refl
|}
        );
      (* Each ♯ is a fresh suspension, and none can be matched on. *)
      rejects ~options:guarded
        (musical ^ "p : s (♯ z) ≡ s (♯ z)\np = refl\n")
        "!=";
      rejects ~options:guarded
        (musical ^ "f : ∞ Coℕ → Coℕ\nf (♯ x) = x\n")
        "only a constructor can be applied to arguments in a pattern";
      rejects ~options:guarded
        (musical ^ "f : Coℕ\nf = ♭ (♯ f)\n")
        "termination checking failed for f";
      rejects ~options:guarded
        (musical ^ "id : Coℕ → Coℕ\nid n = n\nf : Coℕ\nf = s (♯ id f)\n")
        "termination checking failed for f");
  it "should check corecursion as the productivity model" (fun () ->
      (* [Productivity] in termination.agda (decision 0494). Pinned Agda
         2.8.0 gives the same four answers. *)
      let stream =
        "open import Agda.Builtin.Coinduction\n\
         data Stream : Set where\n\
        \  cons : ℕ → ∞ Stream → Stream\n\
         tail : Stream → Stream\n\
         tail (cons _ xs) = ♭ xs\n\
         map : (ℕ → ℕ) → Stream → Stream\n\
         map f (cons x xs) = cons (f x) (♯ map f (♭ xs))\n"
      in
      (* A call under a constructor is guarded. *)
      accepts ~options:guarded
        (stream ^ "from : ℕ → Stream\nfrom n = cons n (♯ from (suc n))\n");
      (* Under a destructor the equation has many solutions in the model. *)
      rejects ~options:guarded
        (stream ^ "bad : Stream\nbad = cons 0 (♯ tail bad)\n")
        "termination checking failed for bad";
      (* Guarded in the model, but the call is an argument of map, which the
         syntactic check does not look through. *)
      rejects ~options:guarded
        (stream ^ "nats : Stream\nnats = cons 0 (♯ map suc nats)\n")
        "termination checking failed for nats";
      (* ♯ (♭ t) is a fresh suspension, not t. *)
      rejects ~options:guarded
        (stream
       ^ "back : (t : ∞ Stream) → _≡_ {A = ∞ Stream} (♯ (♭ t)) t\n\
          back t = refl\n")
        "!=");
  it "should refuse each pragma that --safe forbids with Agda's error"
    (fun () ->
      List.iter
        (fun (pragma, message) ->
          rejects ~options:"{-# OPTIONS --safe #-}\n"
            ("data X : Set where\n{-# " ^ pragma ^ " #-}\nf : X → X\nf x = x\n")
            message)
        [
          ( "COMPILE GHC X = data X",
            "[PragmaCompiled] COMPILE pragma not allowed" );
          ("ETA X", "[SafeFlagEta] Cannot use ETA pragma");
          ("INJECTIVE X", "[SafeFlagInjective] Cannot use INJECTIVE pragma");
          ("NON_COVERING", "[SafeFlagNoCoverageCheck] Cannot use NON_COVERING");
          ( "NO_POSITIVITY_CHECK",
            "[SafeFlagNoPositivityCheck] Cannot use NO_POSITIVITY_CHECK" );
          ( "NO_UNIVERSE_CHECK",
            "[SafeFlagNoUniverseCheck] Cannot use NO_UNIVERSE_CHECK" );
          ( "NON_TERMINATING",
            "[SafeFlagNonTerminating] Cannot use NON_TERMINATING" );
          ("POLARITY X", "[SafeFlagPolarity] Cannot use POLARITY pragma");
          ("TERMINATING", "[SafeFlagTerminating] Cannot use TERMINATING pragma");
        ]);
  it
    "should check reflection parents and reserve TC operations for embedded \
     modules" (fun () ->
      (* Name, Meta, and Float are postulates of type Set anywhere. *)
      accepts
        "postulate N F M : Set\n\
         {-# BUILTIN QNAME N #-}\n\
         {-# BUILTIN FLOAT F #-}\n\
         {-# BUILTIN AGDAMETA M #-}\n";
      rejects "N : Set\nN = ℕ\n{-# BUILTIN QNAME N #-}\n"
        "QNAME needs a postulate of type Set";
      rejects "postulate N : Set₁\n{-# BUILTIN FLOAT N #-}\n"
        "FLOAT needs a postulate of type Set";
      let reflection = "open import Agda.Builtin.Reflection using (var)\n" in
      rejects "record T : Set where\n{-# BUILTIN AGDATERM T #-}\n"
        "AGDATERM needs a datatype with exactly 10 constructors";
      rejects "data T : Set where\n  t : T\n{-# BUILTIN AGDATERMVAR t #-}\n"
        "AGDATERMVAR needs a constructor of AGDATERM";
      rejects
        (reflection ^ "{-# BUILTIN AGDATERMVAR zero #-}\n")
        "AGDATERMVAR needs a constructor of AGDATERM";
      rejects
        (reflection ^ "{-# BUILTIN AGDATCMRETURN zero #-}\n")
        "AGDATCMRETURN needs a postulate";
      rejects "postulate r : Set\n{-# BUILTIN AGDATCMANYTHING r #-}\n"
        "unsupported: builtin AGDATCMANYTHING";
      rejects
        "postulate r : Set\n{-# BUILTIN QNAME r #-}\n{-# BUILTIN QNAME r #-}\n"
        "duplicate binding for builtin QNAME";
      rejects
        "data T : Set where\n  a b c d e f : T\n{-# BUILTIN AGDASORT T #-}\n"
        "AGDASORT has unexpected constructor arities";
      rejects
        (reflection ^ "{-# BUILTIN AGDATERMVAR var #-}\n")
        "duplicate binding for builtin AGDATERMVAR";
      rejects "postulate TC : Set → Set\n{-# BUILTIN AGDATCM TC #-}\n"
        "AGDATCM needs its type-checking monad signature";
      rejects "postulate r : Set\n{-# BUILTIN AGDATCMRETURN r #-}\n"
        "AGDATCMRETURN needs AGDATCM");
  it "should check both level parameters of external TC bindings" (fun () ->
      let source returned first last =
        Printf.sprintf
          {|
module test where
open import Agda.Primitive using (Level)
postulate TC : {ℓ : Level} → Set ℓ → Set ℓ
{-# BUILTIN AGDATCM TC #-}
postulate ret : {ℓ : Level} {A : Set ℓ} → A → %s
{-# BUILTIN AGDATCMRETURN ret #-}
postulate bind : {a b : Level} {A : Set a} {B : Set b} → TC %s → (A → TC B) → TC %s
{-# BUILTIN AGDATCMBIND bind #-}
|}
          returned first last
      in
      accepts ~bare:true (source "TC A" "A" "B");
      rejects ~bare:true (source "A" "A" "B") "AGDATCMRETURN needs";
      rejects ~bare:true (source "TC A" "B" "B") "AGDATCMBIND needs";
      rejects ~bare:true (source "TC A" "A" "A") "AGDATCMBIND needs");
  it "should check reflected sorts at their bound field types" (fun () ->
      let source first role =
        "data U : Set where\n  a : " ^ first
        ^ " → U\n\
          \  b c d e : ℕ → U\n\
          \  f : U\n\
           {-# BUILTIN AGDASORT U #-}\n\
           {-# BUILTIN " ^ role ^ " #-}\n"
      in
      accepts (source "ℕ" "AGDASORTLIT a");
      rejects (source "U" "AGDASORTLIT a") "AGDASORTLIT needs";
      rejects (source "ℕ" "AGDASORTLIT f") "AGDASORTLIT needs";
      rejects (source "ℕ" "AGDASORTSET a") "AGDASORTSET needs AGDATERM");
  it "should bind the checked annotation and payload of a reflected abstraction"
    (fun () ->
      let source annotation =
        {|
import Agda.Primitive as P
import Agda.Builtin.String as S
data Box {a : P.Level} (A : Set a) : Set a where
  box : |}
        ^ annotation
        ^ {| → A → Box A
{-# BUILTIN ABS Box #-}
{-# BUILTIN ABSABS box #-}
|}
      in
      accepts (source "S.String");
      rejects (source "A") "ABS needs a universe-polymorphic wrapper";
      rejects
        (source "S.String → S.String")
        "ABS needs a universe-polymorphic wrapper");
  it "should check reflection fields by role independently of declaration order"
    (fun () ->
      let source field unrelated =
        {|
postulate F : Set
{-# BUILTIN FLOAT F #-}
data P : Set where
  u : P
  r : |}
        ^ field
        ^ {| → P
{-# BUILTIN PRECEDENCE P #-}
{-# BUILTIN PRECUNRELATED |}
        ^ unrelated ^ {| #-}
{-# BUILTIN PRECRELATED r #-}
|}
      in
      accepts (source "F" "u");
      rejects (source "F" "r") "PRECUNRELATED needs";
      rejects (source "{x : F}" "u") "PRECRELATED needs";
      rejects (source "ℕ" "u") "PRECRELATED needs");
  it "should require closed nullary constructors for reflected visibility"
    (fun () ->
      let source result =
        "data V : Set where\n  a b c : " ^ result
        ^ "\n\
           {-# BUILTIN HIDING V #-}\n\
           {-# BUILTIN VISIBLE a #-}\n\
           {-# BUILTIN HIDDEN b #-}\n\
           {-# BUILTIN INSTANCE c #-}\n"
      in
      accepts (source "V");
      rejects (source "V → V") "HIDING has unexpected constructor arities";
      rejects
        "data V (X : Set) : Set where\n\
        \  a b c : V X\n\
         {-# BUILTIN HIDING V #-}\n"
        "HIDING needs a closed datatype");
  it "should check both recursion and metadata in reflected blockers" (fun () ->
      let source element =
        {|
postulate M : Set
{-# BUILTIN AGDAMETA M #-}
data B : Set where
  any : List |}
        ^ element
        ^ {| → B
  all : List B → B
  meta : M → B
{-# BUILTIN AGDABLOCKER B #-}
{-# BUILTIN AGDABLOCKERANY any #-}
{-# BUILTIN AGDABLOCKERALL all #-}
{-# BUILTIN AGDABLOCKERMETA meta #-}
|}
      in
      accepts (source "B");
      rejects (source "M") "AGDABLOCKERANY needs");
  it "should distinguish signed zeros during conversion" (fun () ->
      let header = "open import Agda.Builtin.Float\n" in
      accepts (header ^ "p : primFloatEquality -0.0 0.0 ≡ true\np = refl\n");
      rejects (header ^ "p : -0.0 ≡ 0.0\np = refl\n") "!=";
      rejects (header ^ "p : primFloatDiv 0.0 0.0 ≡ 0.0\np = refl\n") "!=";
      rejects (header ^ "f : Float → ℕ\nf 0.0 = 0\nf _ = 1\n") "not a pattern");
  it "should compute the elementary Float functions as Agda does" (fun () ->
      let header = "open import Agda.Builtin.Float\n" in
      let equal (name, lhs, rhs) =
        name ^ " : " ^ lhs ^ " ≡ " ^ rhs ^ "\n" ^ name ^ " = refl\n"
      in
      (* Each value is what pinned Agda 2.8.0 accepts by refl. *)
      accepts
        (header
        ^ String.concat ""
            (List.map equal
               [
                 ("exp1", "primFloatExp 1.0", "2.718281828459045");
                 ("log1", "primFloatLog 1.0", "0.0");
                 ("cos0", "primFloatCos 0.0", "1.0");
                 ("asin1", "primFloatASin 1.0", "1.5707963267948966");
                 ("atan1", "primFloatATan 1.0", "0.7853981633974483");
                 ("cosh0", "primFloatCosh 0.0", "1.0");
                 ("acosh1", "primFloatACosh 1.0", "0.0");
                 ("atanh0", "primFloatATanh 0.0", "0.0");
                 ("pow", "primFloatPow 2.0 10.0", "1024.0");
                 ("root", "primFloatPow 2.0 0.5", "1.4142135623730951");
                 ("diagonal", "primFloatATan2 1.0 1.0", "0.7853981633974483");
                 ("left", "primFloatATan2 0.0 -1.0", "3.141592653589793");
                 ("below", "primFloatATan2 -0.0 -1.0", "-3.141592653589793");
               ]));
      rejects
        (header ^ equal ("exp1", "primFloatExp 1.0", "2.7182818284590455"))
        "!=";
      (* GHC's atan2 keeps the sign of a zero ordinate on the left. *)
      rejects
        (header
        ^ equal ("below", "primFloatATan2 -0.0 -1.0", "3.141592653589793"))
        "!=");
  it "should check primitive signatures and leave open applications stuck"
    (fun () ->
      let float = "open import Agda.Builtin.Float\n" in
      accepts
        (float
       ^ "open import Agda.Builtin.Reflection\n\
          plus : Float → Float → Float\n\
          plus = primFloatPlus\n\
          shown : Float → _\n\
          shown = primShowFloat\n");
      (* IEEE equality cannot identify an unknown argument with itself. *)
      rejects
        (float
       ^ "same : (x : Float) → primFloatEquality x x ≡ true\nsame x = refl\n")
        "!=";
      rejects "postulate F : Set\nprimitive primFloatSqrt : F → F\n"
        "primitive needs the FLOAT builtin";
      rejects
        "postulate F : Set\n\
         {-# BUILTIN FLOAT F #-}\n\
         primitive primFloatSqrt : F → ℕ\n"
        "primFloatSqrt does not have the type of the primitive";
      rejects
        "postulate F : Set\n\
         {-# BUILTIN FLOAT F #-}\n\
         primitive primFloatAnything : F → F\n"
        "unsupported: primitive primFloatAnything")

(* Generated equations over the natural-number, character, string, integer,
   and word primitives, compared with pinned Agda 2.8.0. *)
let () =
  describe "primitives differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let choose state list = List.nth list (pick state (List.length list)) in
  (* Characters as Agda literals with their code points. *)
  let characters =
    [
      ("a", 97);
      ("Z", 90);
      ("7", 55);
      (" ", 32);
      ("\\t", 9);
      ("\\n", 10);
      ("λ", 955);
      ("Λ", 923);
      ("é", 233);
      ("ß", 223);
      ("٣", 1635);
      ("\\DEL", 127);
      ("\\160", 160);
      ("f", 102);
      ("G", 71);
      ("'", 39);
      ("\"", 34);
      ("ℕ", 8469);
    ]
  in
  let char (literal, _) =
    if literal = "'" then "'\\''" else "'" ^ literal ^ "'"
  in
  (* A string literal for the given UTF-8 text. *)
  let quote text =
    let buffer = Buffer.create 16 in
    Buffer.add_char buffer '"';
    String.iter
      (function
        | '"' -> Buffer.add_string buffer "\\\""
        | '\\' -> Buffer.add_string buffer "\\\\"
        | '\n' -> Buffer.add_string buffer "\\n"
        | '\t' -> Buffer.add_string buffer "\\t"
        | c -> Buffer.add_char buffer c)
      text;
    Buffer.add_char buffer '"';
    Buffer.contents buffer
  in
  let words = [ ""; "a"; "ab"; "ba"; "λx"; "x\"y"; "\\"; "\n"; "αβγ" ] in
  let rec div_helper k m n j =
    if n = 0 then k
    else if j = 0 then div_helper (k + 1) m (n - 1) m
    else div_helper k m (n - 1) (j - 1)
  in
  let rec mod_helper k m n j =
    if n = 0 then k
    else if j = 0 then mod_helper 0 m (n - 1) m
    else mod_helper (k + 1) m (n - 1) (j - 1)
  in
  let bool b = if b then "true" else "false" in
  (* Each equation is right or, one time in four, has one mistake. Where the
     answer depends on Unicode classification or on how [show] escapes, the
     right-hand side is drawn from the plausible answers. *)
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for d = 0 to pick state 4 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let p left right =
        add (Printf.sprintf "p%d : %s ≡ %s\np%d = refl\n" d left right d)
      in
      let number n = string_of_int (pick2 n (n + 1)) in
      match pick state 16 with
      | 0 ->
          let a = pick state 200 and b = pick state 200 in
          let op, value =
            choose state [ ("+", a + b); ("*", a * b); ("-", max 0 (a - b)) ]
          in
          p (Printf.sprintf "%d %s %d" a op b) (number value)
      | 1 ->
          let a = pick state 6 and b = pick state 6 in
          let op, value = choose state [ ("==", a = b); ("<", a < b) ] in
          p (Printf.sprintf "(%d %s %d)" a op b) (bool (value <> wrong))
      | 2 ->
          let k = pick state 4 and m = pick state 5 and n = pick state 30 in
          let j = pick state (m + 1) in
          let name, value =
            choose state
              [
                ("div-helper", div_helper k m n j);
                ("mod-helper", mod_helper k m n j);
              ]
          in
          p (Printf.sprintf "%s %d %d %d %d" name k m n j) (number value)
      | 3 ->
          let c = choose state characters in
          p ("primCharToNat " ^ char c) (number (snd c))
      | 4 ->
          let n =
            choose state
              [
                65;
                955;
                0xD7FF;
                0xD800;
                0xDFFF;
                0xE000;
                0x10FFFF;
                0x110000;
                0x110000 + 66;
                0x220000 + 0xD800;
              ]
          in
          let wrapped = n mod 0x110000 in
          let value =
            if wrapped >= 0xD800 && wrapped <= 0xDFFF then 0xFFFD else wrapped
          in
          p
            (Printf.sprintf "primCharToNat (primNatToChar %d)" n)
            (string_of_int
               (if not wrong then value else if value <> n then n else n + 1))
      | 5 ->
          let predicate =
            choose state
              [
                "primIsLower";
                "primIsDigit";
                "primIsAlpha";
                "primIsSpace";
                "primIsAscii";
                "primIsLatin1";
                "primIsPrint";
                "primIsHexDigit";
              ]
          in
          p
            (Printf.sprintf "%s %s" predicate (char (choose state characters)))
            (bool (pick state 2 = 0))
      | 6 ->
          let c, cases =
            choose state
              [
                ("a", [ "a"; "A" ]);
                ("G", [ "G"; "g" ]);
                ("λ", [ "λ"; "Λ" ]);
                ("Λ", [ "Λ"; "λ" ]);
                ("ß", [ "ß"; "S" ]);
                ("é", [ "é"; "É" ]);
                ("7", [ "7" ]);
              ]
          in
          p
            (Printf.sprintf "%s %s"
               (choose state [ "primToUpper"; "primToLower" ])
               (char (c, 0)))
            (char (choose state cases, 0))
      | 7 ->
          let a = choose state words and b = choose state words in
          p
            (Printf.sprintf "primStringAppend %s %s" (quote a) (quote b))
            (quote (if wrong && a <> b then b ^ a else a ^ b))
      | 8 ->
          let text, list =
            choose state
              [
                ("ab", [ "a"; "b" ]);
                ("λx", [ "λ"; "x" ]);
                ("", []);
                ("a\"", [ "a"; "\"" ]);
              ]
          in
          let list = if wrong then List.rev list @ [ "a" ] else list in
          let list =
            String.concat " ∷ " (List.map (fun c -> char (c, 0)) list @ [ "[]" ])
          in
          if pick state 2 = 0 then p ("primStringToList " ^ quote text) list
          else p ("primStringFromList (" ^ list ^ ")") (quote text)
      | 9 ->
          let n = pick state 1000 in
          p ("primShowNat " ^ string_of_int n) (quote (number n))
      | 10 ->
          let k = pick state 50 in
          if pick state 2 = 0 then
            p
              ("primShowInteger (pos " ^ string_of_int k ^ ")")
              (quote (number k))
          else
            p
              ("primShowInteger (negsuc " ^ string_of_int k ^ ")")
              (quote ("-" ^ string_of_int (pick2 (k + 1) k)))
      | 11 ->
          let a = choose state words and b = choose state words in
          let name =
            choose state [ "primStringEquality"; "primCharEquality" ]
          in
          if name = "primCharEquality" then
            let c = choose state characters and e = choose state characters in
            p
              (Printf.sprintf "primCharEquality %s %s" (char c) (char e))
              (bool (snd c = snd e <> wrong))
          else
            p
              (Printf.sprintf "primStringEquality %s %s" (quote a) (quote b))
              (bool (a = b <> wrong))
      | 12 ->
          (* How [show] escapes is drawn from Haskell's escapes and the text
             unchanged. *)
          let shown, candidates =
            choose state
              [
                ("primShowChar 'a'", [ "'a'"; "a" ]);
                ("primShowChar '\\n'", [ "'\\n'"; "'\n'" ]);
                ("primShowChar '\\''", [ "'\\''"; "'''" ]);
                ("primShowChar 'λ'", [ "'λ'"; "'\\955'" ]);
                ("primShowString \"a\\\"b\"", [ "\"a\\\"b\""; "\"a\"b\"" ]);
                ("primShowString \"λ\"", [ "\"λ\""; "\"\\955\"" ]);
                ("primShowString \"\\\\\"", [ "\"\\\\\""; "\"\\\"" ]);
                ("primShowString \"\\t\"", [ "\"\\t\""; "\"\t\"" ]);
              ]
          in
          p shown (quote (choose state candidates))
      | 13 ->
          let text, value =
            choose state
              [
                ("", "nothing");
                ("ab", "just ('a' , \"b\")");
                ("λ", "just ('λ' , \"\")");
              ]
          in
          p
            ("primStringUncons " ^ quote text)
            (if wrong then if text = "" then "just ('a' , \"\")" else "nothing"
             else value)
      | 14 ->
          let n = pick state 100000 in
          p
            (Printf.sprintf "primWord64ToNat (primWord64FromNat %d)" n)
            (number n)
      | _ ->
          let n = 1 lsl (20 + pick state 20) in
          p
            (Printf.sprintf "%d * 2" n)
            (Printf.sprintf "%d + %d%s" n n (pick2 "" " + 1"))
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude
    ^ "open import Agda.Builtin.Nat using (_-_; _==_; _<_; div-helper; \
       mod-helper)\n\
       open import Agda.Builtin.Maybe\n\
       open import Agda.Builtin.Sigma\n\
       open import Agda.Builtin.Int\n\
       open import Agda.Builtin.Char\n\
       open import Agda.Builtin.String\n\
       open import Agda.Builtin.Word\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "B%d" i, generate state))
  in
  match Sys.getenv_opt "AGX_PRIMITIVES_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_PRIMITIVES_SEED") in
          let count = int_of_string (Sys.getenv "AGX_PRIMITIVES_COUNT") in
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
        "RARRRAARRARAAAARRRRRRRRAAAARAARRARRAAAARARRAAAARARARRRRRRRRRRARRRRARRRAAARARRRRAARRAARAARARRRARRRRARARRRRRARRRARRRRARARAARRARRRRRRRARAAARRRARAAARRRARRRRAARAAARARRARRAARRAARRARARRARRRRARRRRARAAARARRARARAAAAARARAARRRRRRRRAARARRARRRAARRARRARAARRRAARAAARAAARRRARARRARAARARARRRAARARRRRRRRRAAARAARRRRRAARAARARRRRRRARAARRRRRRARARRRARARRAAAARARARARRAARRAARRRRARAAAARAARRARAAAARARRARRRAAAARAARRARRAAAARARRAAAARARARRRRRRRRRRRRRRRARRRAAARAARRRAARRAARAARARRRARRRRARARRRRRARRRARRRRARARAARRARRRRRARARAARRRRARRAARRRARRRRAARAAARRRRARRAARRAARRARARRARRRRARRRAARRAARARRARARAAAAARARAARRRRARRRAARAARARRRAARRARRARAAARRAARRAARAAARRRRRARRARAAAARRRRRAARRRRRRRRRRAAARAARRRARAARRAAAARRRRRARAARRRRRRARARRRARARRAAAARARARARRAARRAARRRRARAAAARAARRARAAAARARRRRRRAAAARAARRARRAAAARARRAAAARARARRRRRRRRRRARRRRARRRAAARAARRRAARRARRRRRARRRARRRRARARRRRRARRRARRRRARARAARRARRRRRRRARAARRRRARRARRRRARARRAARAAARRRRARRARRRAARRARRRRARRRRARRRAAARAARARRARARAAAAARARAARRRRRRRRRARAARARRAAARRARRARAARRRAARAAARAAARRRRRRRRARAAAARARRRAARRRRRRRRRRAAARRARRRRRAARRAAAARRRRRARAARRRRRRARARRRARARRAAAARARRRARRAARRAARRRRARAAAARARRRARAAAAARARARRRAAAARAARRARRAAARRARAAAAARARARRRRRRRRRRRRRRRARRRAAARARRRRAARRARRRARARRRARRRRARARRRRRARRRARRRRARRRAARRARRRRRARARAARRRRARAAARRRARRRRAARAAARRRRARRAARRAARRARRRRARRRRARRRRAARAARARRARARAAAAARARAARRRRRRRRAARARRARRRAARRARRARAAARRAARAAARAAARRAARARRARAARARARRRAARARRRRRRRRAAARRRRRRARAARAARAARRRRRARAARARRRRARARRRARARRAAAARARRRARRAARRAARRRRARAAAARAARRARAAAAAAARARRRAAAARAARRARRAAAARARAAAAARARARRRRRRRRRRARRRRARRRAAARARRRRAARRAAAAARARRRARRRRARARRRRRARRRARRRRARRRAARRARRRRRRRARAARRRRARRARRRRARRRRAARAAARARRARRARRRAARRARARRARRRRARRRAARAAARARRARARAAAAARARAARRRRRRRRAARAARARRRAARRARRARAARRRAARAAARAAARRRARRRRARAAAARARRRAARARRRRRRRRAAARRRRRRRRAARRARARRARRRARAARRRRRRARARRRARARRAAAARARARARRAARRAARRRRARAAAARARRRARAAAAAAARRRRRAAAARAARRARRAAAARARAAAAARARARRRRRRRRRRARRRRARRRAAARAARRRAARRAAARARARRRARRRRARARRRRRARRRARRRRARRRAARRARRRRRRRARAARRRRARAAARRRARRRRAARAAARARRARRARRRAARRARARRARRRRARRRAARRAARARRARARAAAAARARAARRARRRRRRARAARARRRAARRARRARAAARRAARRAARAAARRAARARRARAARARARRRAARRRRRRRRRRAAARAARRRARAARRAAARRRRRRARAARRRRRRARARRRARARRAAAARARRRARRAARRAARRRRARAAAARRRRRARAAAARAARARRRAAAARAARRARRAAAARARRAAAARARARRRRRRARRRRRRRRARRRAAARARRRRAARRAARAARARRRARRRRAAARRRRRARRRARRRRARARAARRAARRRRARARAARRRRARRARRRRARRRRAARAAARARRARRARRRAARRARARRARRRRARRRRAAAAARARRARARAAAAARARAARRARARRRAARAARARRRAARRARRARAARRRAARAAARAAARRAARARRARAAAARRRRRAARARRRRRRRRAAARAARRRRRAARRAAAARRRRRARAARRRRRRARRRRRARARRAAAARARARARRAARRAARRRRARAARARAARRARAAAAARARARRRAAAARAARRARRAAAARARRAAAARARARRRRRRRRRRARRRRARRRAAARARRRRAARRAARARRARRRARRRRARARRRRRARRRARRRRARARAARRARRRRRRRARAARRRRARAAARRRARRRRAARAAARRRRARRARRRAARRRRRRRARRRRARRRRAAAAARARRARARAAAAARARAARRRRARRRAARAARARRAAARRARRARAARRRAARAAARAAARRRARARRRRAAAARRRRRAARRRRRRRRRRAAARARRRRRRAARRAAARRRRRRARAARARRRRARRRRRARARRAAAARARARARRAARRAARRRRARAAAARARRRARAAAAAARRARRRAAAARAARRARRAAAARARRAAAARARARRRRRRRRRRRRRRRARRRAAARAARRRAARRAAARARARRRARRRRARARRRRRARRRARRRRARRRAARRARRRRRARARAARRRRARRAARRRAARRRAARAAARRRRARRARRRAARRARR"
      in
      it "should reduce generated primitive equations as pinned Agda does"
        (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"8924d9b2615fc0f994675cb46b8feaf8"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "B%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
