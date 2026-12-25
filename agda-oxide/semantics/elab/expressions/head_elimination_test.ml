let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head elimination" @@ fun it ->
  Head_projections_test.register it;
  it "should retry a blocked index before selecting a postfix field" (fun () ->
      let source tail =
        {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma using (Σ; _,_; snd; fst)
data J : Set where
  c : J
  t : Nat → J
  eq : Nat → Nat → J
data E (x y : Nat) : Set where e : E x y
data T (x : Nat) : Set where tm : T x
data C : Set where cc : C
F : J → Set
F c = C
F (t x) = T x
F (eq x y) = E x y
W : J → Set
W c = Nat
W (t x) = C
W (eq x y) = Σ C λ _ → Σ (T x) λ _ → T y
mapJ : J → J
mapJ c = c
mapJ (t x) = eq x x
mapJ (eq x y) = eq x y
opaque
  sub : {j : J} → F j → Nat → F (mapJ j)
  sub {c} _ _ = cc
  sub {t x} _ _ = e
  sub {eq x y} _ _ = e
  wf : {j : J} → F j → W j
  wf {c} _ = 0
  wf {t x} _ = cc
  wf {eq x y} _ = cc , tm , tm
refl : {x : Nat} → T x → E x x
refl _ = e
|}
        ^ tail
      in
      let sample body =
        source ("pick : (x : Nat) → T x → T x\npick x p = " ^ body ^ "\n")
      in
      accepts ~bare:true (sample "wf (sub (refl p) 0) .snd .snd");
      accepts ~bare:true (sample "wf (sub p 0) .snd .snd");
      rejects ~bare:true (sample "wf (sub _ 0) .snd .snd") "not a field";
      rejects ~bare:true (sample "wf (sub (refl p) cc) .snd .snd") "!=<";
      rejects ~bare:true (sample "wf p .snd .snd") "not a field";
      let projections field =
        source
          ("pick : (x y : Nat) → E x y → T x\npick x y p = wf (sub p 0) .snd ."
         ^ field ^ "\n")
      in
      accepts ~bare:true (projections "fst");
      rejects ~bare:true (projections "snd") "!=<");
  it "should settle projected endpoints before comparing their images"
    (fun () ->
      let options = "{-# OPTIONS --lossy-unification #-}\n" in
      let source proof =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
ap : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f refl = refl
T = Σ Nat (λ _ → Nat)
proj : T → Nat
proj x = snd x
postulate
  pair : {x y : T} → fst x ≡ fst y → snd x ≡ snd y → x ≡ y
  test : (a b c d : Nat) (p : a ≡ b) (q : c ≡ d) → ap proj (pair p %s) ≡ refl
|}
          proof
      in
      accepts ~bare:true ~options (source "(refl {x = c})");
      rejects ~bare:true ~options (source "q") "!=<");
  it "should infer both universe levels from a later family argument" (fun () ->
      let options = "{-# OPTIONS --cubical --lossy-unification #-}\n" in
      let source index =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Cubical.Path using (_≡_)

P : {ℓ : Level} → Set ℓ → Set ℓ
P A = (x y : A) → x ≡ y
F : {ℓ : Level} → Nat → Set ℓ → Set ℓ
F 0 A = A
F 1 A = P A
F (suc (suc n)) A = (x y : A) → F (suc n) (x ≡ y)
postulate
  T : ∀ {ℓ ℓ'} → Set ℓ → Set ℓ' → Nat → Set (ℓ ⊔ ℓ')
  h : ∀ {ℓ ℓ'} {C : Set ℓ} {D : Set ℓ'} (n m : Nat) → F (2 + n) (T C D m)
test : ∀ {ℓ ℓ'} {C : Set ℓ} {D : Set ℓ'} (m : Nat)
  → (f : Nat → T C D m) (b : T C D m)
  → (g : {B : Nat → Set (ℓ ⊔ ℓ')} → ((x : Nat) → F 1 (B x)) → B zero → (x : Nat) → B x)
  → f zero ≡ b → (x : Nat) → f x ≡ b
test m f b g p = g (λ _ → h |}
        ^ index ^ {| _ _ _) p
|}
      in
      accepts ~options ~bare:true (source "_");
      rejects ~options ~bare:true (source "1") "!=<");
  it "should count a reexported record method once per original receiver"
    (fun () ->
      let source extra =
        {|
open import Agda.Builtin.Bool
record Inner : Set where
  field bit : Bool
module M (A : Set) where
  record R : Set where
    no-eta-equality
    field inner other : Inner
    open Inner inner renaming (bit to output) public
|}
        ^ extra
        ^ {|
  open R public
module _ (A : Set) where
  open M A
  open R
  read : R → Bool
  read r = r .output
|}
      in
      accepts ~bare:true (source "");
      rejects ~bare:true
        (source "    open Inner other renaming (bit to output) public")
        "several matching candidates can be applied");
  it "should resolve enclosing instances on copied constructors" (fun () ->
      let source =
        {|
module Test where
open import Agda.Builtin.Nat using (Nat; zero)

module Inner (A : Set) where
  data D : Set where
    mk : A → D

record R (V : Set) : Set where
  field val : V
module Via {V : Set} {{r : R V}} where
  open Inner Nat public
|}
      in
      accepts ~bare:true
        (source
       ^ {|
example : {V : Set} {{r : R V}} → Via.D
example = Via.mk zero
written : {V : Set} {{r : R V}} → Via.D
written {{r}} = Via.mk {{r}} zero
|}
        );
      rejects ~bare:true
        (source ^ "missing : Inner.D Nat\nmissing = Via.mk zero\n")
        "No instance");
  it "should reject a later index that contradicts a solved alias" (fun () ->
      let source last =
        {|
{-# OPTIONS --safe --lossy-unification #-}
module test where
data Bit : Set where lo hi : Bit
copy : Bit → Bit
copy x = x
data Triple : Bit → Bit → Bit → Set where
  pack : {x : Bit} → Triple x lo x
use : {k : Bit} → Triple k k (copy |}
        ^ last ^ ") → Bit\nuse _ = lo\ntest : Bit\ntest = use pack\n"
      in
      accepts ~bare:true (source "lo");
      rejects ~bare:true (source "hi") "!=<");
  it
    "should infer both fields before comparing a composed function's large \
     image" (fun () ->
      let source ?(eta = true) depth second =
        let rec expand = function
          | 0 -> "x"
          | n -> "double (" ^ expand (n - 1) ^ ")"
        in
        Printf.sprintf
          {|
{-# OPTIONS --lossy-unification #-}
module test where
data Bit : Set where lo hi : Bit
record Pair : Set where
%s  constructor pair
  field first second : Bit
data Out : Set where
  out : Bit → Bit → Out
  fork : Out → Out → Out
double : Out → Out
double x = fork x x
expand : Out → Out
expand x = %s
pack : Pair → Out
pack p = expand (out (Pair.first p) %s)
compose : (Pair → Out) → (Bit → Pair) → Bit → Out
compose f g b = f (g b)
postulate Q : Out → Set
P : (Bit → Out) → Set
P f = (b : Bit) → Q (f b)
postulate derive : {g : Bit → Pair} → P (compose pack g)
test : P (λ b → expand (out b hi))
test = derive
|}
          (if eta then "" else "  no-eta-equality\n")
          (expand depth) second
      in
      let both = "(Pair.second p)" in
      accepts ~bare:true (source 20 both);
      rejects ~bare:true (source 1 "lo") "!=<";
      rejects ~bare:true (source 1 "hi") "unsolved metavariable";
      rejects ~bare:true (source ~eta:false 1 both) "unsolved metavariable");
  it "should infer an index when a family unfolds to an explicit function"
    (fun () ->
      let source goal index =
        Printf.sprintf
          {|
module test where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Primitive using (Level)
open import Agda.Builtin.Cubical.Path using (_≡_)

P : {ℓ : Level} → Set ℓ → Set ℓ
P A = (x y : A) → x ≡ y

F : {ℓ : Level} → Nat → Set ℓ → Set ℓ
F 0 A = A
F 1 A = P A
F (suc (suc n)) A = (x y : A) → F (suc n) (x ≡ y)

test : {A : Set} (a : A) (f : A → Nat) (b : Nat)
  → (g : {B : A → Set} → ((x : A) → %s (B x)) → B a → (x : A) → B x)
  → (h : {C : Set} → ∀ n → F (2 + n) C)
  → f a ≡ b → (x : A) → f x ≡ b
test a f b g h p = g (λ _ → h %s _ _) p
|}
          goal index
      in
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let implicit = source "F 1" "_" in
      accepts ~bare:true ~options implicit;
      accepts ~bare:true ~options (source "F 1" "zero");
      rejects ~bare:true ~options (source "F 1" "1") "!=<";
      rejects ~bare:true ~options (source "P" "_") "unsolved metavariable";
      rejects ~bare:true ~options:"{-# OPTIONS --safe --cubical #-}\n" implicit
        "unsolved metavariable");
  it "should infer the partial family and check both sides on the overlap"
    (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source ?(target = "A") faces right =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical
  using (I; Partial; PartialP; IsOne1; IsOne2; primPOr)
  renaming (primIMax to _∨_)
test : (i j : I) (A B : Partial (i ∨ j) Set) (u v : PartialP (i ∨ j) A)
     → PartialP (i ∨ j) %s
test i j A B u v = primPOr %s (λ z → u (IsOne1 i j z)) (λ z → %s)
|}
          target faces right
      in
      let rhs = "u (IsOne2 i j z)" in
      accepts ~bare:true ~options (source "i j" rhs);
      let reject faces right =
        rejects ~bare:true ~options (source faces right)
      in
      reject "i j" "v (IsOne2 i j z)" "on the overlap";
      reject "i i" rhs "IsOne i !=< IsOne j";
      reject "i j" "_" "unsolved metavariable";
      let foreign faces =
        rejects ~bare:true ~options (source ~target:"B" faces rhs) "!=<"
      in
      foreign "i j";
      foreign "i j {A = A}");
  it "should honor erased parameters while keeping constructor fields live"
    (fun () ->
      let source field body =
        {|{-# OPTIONS --erasure #-}
module test where
data N : Set where z : N
data Box (@0 n : N) : Set where
  pack : |}
        ^ field
        ^ {|Box n
data Wrap (A : Set) : Set where wrap : A → Wrap A
f : (@0 n : N) → Wrap (Box n)
f n = |}
        ^ body ^ "\n"
      in
      accepts ~bare:true (source "" "let v = pack in wrap v");
      accepts ~bare:true (source "" "wrap (pack {n})");
      rejects ~bare:true (source "" "wrap (pack {z})") "z !=< n";
      rejects ~bare:true (source "" "wrap (pack {Box n})") "Set !=< N";
      rejects ~bare:true
        (source "N → " "wrap (pack {n} n)")
        "[VariableIsErased]");
  it "should infer a hidden projection parameter from the principal argument"
    (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat)

record Box (A : Set) : Set where
  field unbox : A
open Box using (unbox)

read : Box Nat → %s
read x = x .unbox
|}
          result
      in
      accepts ~bare:true (source "Nat");
      rejects ~bare:true (source "Bool") "!=<");
  it "should compare the arguments of a known record's field as Agda does"
    (fun () ->
      let source ?(options = "{-# OPTIONS --lossy-unification #-}") tail =
        options
        ^ {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma
data Proof : Nat → Set where
Q : Set
Q = Σ Nat Proof
data Less : Nat → Nat → Set where
record Order (A : Set) : Set₁ where
  field _<_ : A → A → Set
open Order {{...}}
instance
  order : Order Q
  order = record { _<_ = λ p q → Less (fst p) (fst q) }
other : Order Q
other = record { _<_ = λ p q → Less (fst q) (fst p) }
postulate
  a b d : Q
  make : (p : Q) → p < d
  dense : (p q : Q) → p < q → Σ Q λ x → Σ (p < x) λ _ → x < q
  hidden : {p : Q} → p < d
  under : {p : Q} → Nat → p < d
  use : (p q : Q) → p < q → Nat
|}
        ^ tail ^ "\n"
      in
      let unsolved = "unsolved metavariable" in
      accepts ~bare:true (source "t : a < d\nt = make _");
      accepts ~bare:true
        (source "t : a < b → Σ Q λ x → Σ (a < x) λ _ → x < b\nt l = dense _ _ l");
      (* The proof in the pair does not occur in the relation. *)
      rejects ~bare:true (source ~options:"" "t : a < d\nt = make _") unsolved;
      rejects ~bare:true (source "t : _<_ {{other}} a d\nt = make _") "!=<";
      (* Agda reduces the type of [l] before it compares it. *)
      accepts ~bare:true (source "t : a < b → Nat\nt l = use a b l");
      rejects ~bare:true (source "t : a < b → Nat\nt l = use a _ l") unsolved;
      rejects ~bare:true (source "t : a < b → Nat\nt l = use _ _ l") unsolved;
      accepts ~bare:true (source "t : a < d\nt = hidden");
      accepts ~bare:true (source "t : a < d\nt = under 0"))
