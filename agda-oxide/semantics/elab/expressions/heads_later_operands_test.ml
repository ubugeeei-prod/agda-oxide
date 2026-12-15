let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer the motive before inserting a base case's hidden arguments"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source result =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
data One : Set where
  point : One
elim : {P : One → Set} → P point → (x : One) → P x
elim d point = d
base : {A : Set} {a b : A} → Nat → a ≡ b → a ≡ b
base n p = p
lemma : One → {a b : Nat} → Nat → a ≡ b → |}
        ^ result ^ "\nlemma = elim base\n"
      in
      accepts ~bare:true ~options (source "a ≡ b");
      rejects ~bare:true ~options (source "b ≡ a") "!=<");
  it "should infer nested motives before specializing a partially applied base"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source result step =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
data One : Set where
  point : One
J>_ : {P : One → Set} → P point → (x : One) → P x
(J> d) point = d
infix 10 J>_
base : Nat → {a b : Nat} → Nat → a ≡ b → a ≡ b
base m n p = p
lemma : One → One → {a b : Nat} → Nat → a ≡ b → |}
        ^ result ^ "\nlemma = J> (J> base " ^ step ^ ")\n"
      in
      accepts ~bare:true ~options (source "a ≡ b" "0");
      rejects ~bare:true ~options (source "b ≡ a" "0") "!=<";
      rejects ~bare:true ~options (source "a ≡ b" "point") "!=<");
  it "should preserve applied steps across a universe join" (fun () ->
      accepts ~bare:true ~options:"{-# OPTIONS --safe --without-K #-}\n"
        {|open import Agda.Primitive
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
infixr 0 _⟨_⟩_
infix 4 _∼_
_∼_ : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
X ∼ Y = Σ (X → Y) (λ _ → Y → X)
_⟨_⟩_ : ∀ {a b c} (X : Set a) {Y : Set b} {Z : Set c} → X ∼ Y → Y ∼ Z → X ∼ Z
_ ⟨ (f , g) ⟩ (h , k) = (λ x → h (f x)) , (λ z → g (k z))
record Lift (b : Level) {a} (X : Set a) : Set (a ⊔ b) where
  constructor up
  field down : X
done : ∀ {a} (X : Set a) → X ∼ X
done _ = (λ x → x) , (λ x → x)
turn : ∀ {a b} {X : Set a} {Y : Set b} → X ∼ Y → Y ∼ X
turn (f , g) = g , f
cast : ∀ {a} (X Y : Set a) → X ≡ Y → X ∼ Y
cast X .X refl = done X
test : ∀ {a b} (F : Level → Level) (A : ∀ {i} → Set i → Set (F i))
       (lift : ∀ {i j} (Z : Set i) → A Z ∼ A (Lift j Z))
       (X : Set a) (Y : Set b) → A (Lift b X) ≡ A (Lift a Y) → A X ∼ A Y
test {a} {b} F A lift X Y q =
  A X ⟨ lift X ⟩
  A (Lift b X) ⟨ cast (A (Lift b X)) (A (Lift a Y)) q ⟩
  A (Lift a Y) ⟨ turn (lift Y) ⟩ done (A Y)
|});
  it "should infer a nested lambda's argument from a later operand" (fun () ->
      let functions =
        {|
open import Agda.Builtin.Nat
data Box (A : Set) : Set where
  box : A → Box A
map : {A B : Set} → (A → B) → Box A → Box B
map f (box x) = box (f x)
apply : {A B : Set} → (A → B) → A → B
apply f x = f x
|}
      in
      let hidden body =
        functions
        ^ {|
open import Agda.Builtin.Equality
run : Box ({n : Nat} → n ≡ zero → Nat) → Box Nat
run q = apply (map (λ p → |}
        ^ body ^ ")) q\n"
      in
      accepts ~bare:true (hidden "p refl");
      rejects ~bare:true (hidden "p {suc zero} refl") "1 ≡ 1 !=< 1 ≡ 0";
      rejects ~bare:true (hidden "p _") "unsolved metavariable";
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let lift body =
        functions
        ^ {|
open import Agda.Builtin.Cubical.Path
lift : (x y : Nat) → Box (x ≡ y) → Box (suc x ≡ suc y)
lift x y q = apply (map (λ p i → |}
        ^ body ^ ")) q\n"
      in
      accepts ~bare:true ~options (lift "suc (p i)");
      rejects ~bare:true ~options (lift "suc y") "suc y != suc x";
      rejects ~bare:true ~options (lift "suc x") "suc x != suc y");
  it "should infer a copattern inside a pair from the outer constructor index"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let family body =
        {|
open import Agda.Builtin.Sigma
record R (A : Set) : Set where
  no-eta-equality
  field force : A
open R

data Witness : Bool → Set where
  witness : (x : Bool) → Witness x

data Family : (Bool → R Bool) → Set where
  pack : ∀ {f} → (Σ Bool λ _ → (b : Bool) → R (Witness (force (f b)))) → Family f

wrap : Bool → R Bool
wrap b .force = b

test : (g : Bool → Bool) → Family (λ b → wrap (g b))
test g = pack (true , λ where b .force → |}
        ^ body ^ ")\n"
      in
      accepts ~options
        (family "witness (g _)"
       ^ {|
view : ∀ {f} → Family f → (b : Bool) → Witness (force (f b))
view (pack (_ , p)) b = force (p b)

computes : (g : Bool → Bool) (b : Bool) → view (test g) b ≡ witness (g b)
computes g b = refl
|}
        );
      rejects ~options (family "witness (g true)") "!=<";
      rejects ~options
        (family "witness ((λ _ → g b) _)")
        "unsolved metavariable");
  it "should infer a dependent pair from the next type in a reasoning chain"
    (fun () ->
      let chain index result =
        {|
open import Agda.Builtin.Sigma

record Box : Set where
  field n : ℕ
        refln : n ≡ n
open Box

record Arrow (A B : Set) : Set where
  constructor arr
  field run : A → B
open Arrow

infixr 0 _⟨_⟩_
_⟨_⟩_ : {B C : Set} → (A : Set) → Arrow A B → Arrow B C → Arrow A C
_ ⟨ p ⟩ q = arr λ a → run q (run p a)

family : Σ ℕ (λ _ → ℕ) → Set
family (n , _) = Σ ℕ (λ m → m ≡ n)

test : Arrow Box ℕ
test = Box ⟨ arr (λ e → (|}
        ^ index
        ^ {| , n e) , n e , refln e) ⟩
       Σ (Σ ℕ (λ _ → ℕ)) family ⟨ arr (λ p → fst (fst p)) ⟩
       arr (λ n → |}
        ^ result ^ ")\n"
      in
      accepts
        (chain "n e" "n"
       ^ "works : (x : Box) → run test x ≡ n x\nworks x = refl\n");
      rejects (chain "suc (n e)" "n") "!=<";
      rejects (chain "n e" "refl") "!=<");
  it "should share enclosing parameters when a postfix field infers its record"
    (fun () ->
      let fields =
        {|
module _ (A : Set) (x : A) where
  record R (B : Set) : Set where
    field
      value : B
      proof : x ≡ x
  open R
|}
      in
      let read body =
        fields ^ "  read : ∀ r → r .value ≡ zero → ℕ\n  read r _ = " ^ body
        ^ "\n"
      in
      accepts (read "r .value");
      rejects (read "x") "A !=< Nat";
      rejects
        (fields ^ "  read : ∀ r → r .proof ≡ refl → ℕ\n  read r _ = zero\n")
        "unsolved metavariable");
  it "should allow erased variables and definitions only in compile-time mode"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      accepts ~options
        {|
@0 spec : ℕ → ℕ
spec n = n

keep : (@0 n : ℕ) → (@0 m : ℕ) → ℕ
keep n m = 0

pass : (@0 n : ℕ) → ℕ
pass n = keep n (spec n)

implicit : {@0 n : ℕ} → ℕ
implicit {n} = keep n 0

typed : (@0 n : ℕ) → n ≡ n → ℕ
typed n p = 0
|};
      rejects ~options "leak : (@0 n : ℕ) → ℕ\nleak n = n\n"
        "[VariableIsErased]";
      rejects ~options "@0 spec : ℕ\nspec = 0\n\nrun : ℕ\nrun = spec\n"
        "[DefinitionIsErased]";
      (* An inferred argument of a function that is not erased cannot use an
         erased variable either. *)
      rejects ~options
        "id : {A : Set} → A → A\nid x = x\n\nf : (@0 n : ℕ) → ℕ\nf n = id n\n"
        "[VariableIsErased]";
      rejects "f : @0 ℕ → ℕ\nf _ = 0\n" "[AttributeKindNotEnabled]");
  it "should ensure that the innermost binding of a name wins" (fun () ->
      accepts
        {|
x : ℕ
x = 1
inner : ℕ → ℕ
inner x = x
a : inner 5 ≡ 5
a = refl
shadowed : (λ (x : Bool) → x) true ≡ true
shadowed = refl
nested : (λ (y : ℕ) → λ (y : Bool) → y) 0 false ≡ false
nested = refl
|};
      (* A let-bound definition shadows a variable … *)
      accepts "f : ℕ → ℕ\nf n = let n = 7 in n\na : f 0 ≡ 7\na = refl\n";
      (* … and so does a variable of a local function. *)
      accepts
        {|
f : ℕ → ℕ
f n = g 1
  where
  g : ℕ → ℕ
  g n = n
a : f 0 ≡ 1
a = refl
|});
  it "should ensure that constructors are resolved by the expected type"
    (fun () ->
      let overloaded =
        {|
data Colour : Set where
  red green : Colour
data Light : Set where
  red amber : Light
|}
      in
      accepts (overloaded ^ "c : Colour\nc = red\nl : Light\nl = red\n");
      accepts (overloaded ^ "c : List Colour\nc = red ∷ green ∷ []\n");
      rejects (overloaded ^ "bad = red\n") "ambiguous constructor";
      rejects (overloaded ^ "c : Colour\nc = amber\n") "!=<";
      rejects
        (overloaded ^ "c : ℕ\nc = red\n")
        "no constructor of this name builds");
  it "should resolve path constructors by their carrier and check both ends"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let prefix =
        {|
open import Agda.Builtin.Cubical.Path
data X (A : Set) : Set where
  left right : A → X A
  edge : (a : A) → left a ≡ right a
data Y (A : Set) : Set where
  first last : A → Y A
  edge : (a : A) → first a ≡ last a
data Box (A : Set) : Set where
  box : A → Box A
cong : {A B : Set} {x y : A} → (f : A → B) → x ≡ y → f x ≡ f y
cong f p i = f (p i)
|}
      in
      let through_box endpoint =
        prefix ^ "test : {A : Set} (a : A) → box (left a) ≡ box (" ^ endpoint
        ^ " a)\ntest a = cong box (edge a)\n"
      in
      accepts ~bare:true ~options (through_box "right");
      rejects ~bare:true ~options (through_box "left") "!=< PathP";
      accepts ~bare:true ~options
        (prefix ^ "test : {A : Set} (a : A) → left a ≡ right a\ntest = edge\n"));
  it "should infer a projected path from a congruence argument" (fun () ->
      let observe point =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma

cong : {A B : Set} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
cong f p i = f (p i)

module _ {A : Set} (x : A) where
  Fibre = Σ A (λ y → x ≡ y)
  observe : (u v : Fibre) → u ≡ v → u .fst ≡ v .fst
  observe u v p = cong (λ t → t .snd |}
        ^ point ^ ") p\n"
      in
      accepts ~bare:true (observe "i1");
      rejects ~bare:true (observe "i0") "!=<");
  it "should wait for a later operand to determine an overloaded path"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let prefix =
        {|
open import Agda.Builtin.Cubical.Path
data X : Set where
  xl xr : X
  edge : xl ≡ xr
data Y : Set where
  yl yr : Y
  edge : yl ≡ yr
pick : {A : Set} {x y : A} → x ≡ y → A → Set₁
pick _ _ = Set
|}
      in
      let pick value =
        prefix ^ "test : Set₁\ntest = pick edge " ^ value ^ "\n"
      in
      accepts ~bare:true ~options (pick "xl");
      accepts ~bare:true ~options (pick "yr");
      rejects ~bare:true ~options (pick "_") "ambiguous constructor";
      rejects ~bare:true ~options
        (prefix ^ "test : xr ≡ xl\ntest = edge\n")
        "!=< PathP";
      rejects ~bare:true ~options
        (prefix ^ "data Z : Set where\n  z : Z\ntest : z ≡ z\ntest = edge\n")
        "no constructor of this name builds");
  it "should keep a path constructor when its last argument is a point"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source argument =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data D : Set where
  l r : Nat → D
  push : (n : Nat) → l n ≡ r n
data E (A B : Set) : Set where
  il : A → E A B
  ir : B → E A B
  push : ∀ x y → il x ≡ ir y
pack : ∀ {A : Set} {x y : A} → x ≡ y → A
pack {x = x} p = x
test : (n : Nat) → l n ≡ l n
test n i = pack (λ j → push |}
        ^ argument ^ " j)\n"
      in
      accepts ~bare:true ~options (source "n");
      rejects ~bare:true ~options (source "(suc n)") "!=<");
  it "should inspect the inner path of a square constructor" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      accepts ~bare:true ~options
        {|
open import Agda.Builtin.Cubical.Path
data X : Set where
  x : X
  square : _≡_ {A = x ≡ x} (λ _ → x) (λ _ → x)
data Y : Set where
  y : Y
  square : _≡_ {A = y ≡ y} (λ _ → y) (λ _ → y)
test : _≡_ {A = x ≡ x} (λ _ → x) (λ _ → x)
test = square
|});
  it "should infer an overloaded local constructor from later uses" (fun () ->
      let pairs =
        {|
infixr 4 _,_
record A : Set where
  constructor _,_
  field fst snd : ℕ
record B : Set where
  constructor _,_
  field fst snd : ℕ
use : A → ℕ
use = A.fst
useB : B → ℕ
useB = B.snd
|}
      in
      accepts
        (pairs
       ^ {|
first : ℕ → ℕ
first n = f
  where
  p = n , 1
  f = use p

second : ℕ → ℕ
second n = let p = 0 , n in useB p

both : ∀ n → first n ≡ second n
both n = refl
|}
        );
      rejects
        (pairs ^ "ok : ℕ\nok = 0\n  where\n  p = 0 , 1\n")
        "ambiguous constructor";
      rejects
        (pairs ^ "bad : ℕ\nbad = use p\n  where\n  p = 0 , true\n")
        "Bool !=< Nat";
      rejects
        (pairs ^ "bad : ℕ\nbad = use p + useB p\n  where\n  p = 0 , 1\n")
        "A !=< B");
  it "should use the result to infer hidden inputs of sections" (fun () ->
      let prefix =
        {|
data _⊎_ (A B : Set) : Set where
  left : A → A ⊎ B
  right : B → A ⊎ B

[_,_] : {A B : Set} {C : A ⊎ B → Set} →
        ((x : A) → C (left x)) → ((x : B) → C (right x)) →
        (x : A ⊎ B) → C x
[ f , g ] (left a) = f a
[ f , g ] (right b) = g b

infixr 9 _∘_
_∘_ : {A B C : Set} → (B → C) → (A → B) → A → C
(f ∘ g) x = f (g x)

module _ (P Q R : ℕ → Bool → Set) where
  lift : (∀ {x y} → P x y → Q x y) ⊎ (∀ {x y} → P x y → R x y) →
         ∀ {x y} → P x y → Q x y ⊎ R x y
  lift =
|}
      in
      let lift body = prefix ^ "    " ^ body ^ "\n" in
      accepts (lift "[ left ∘_ , right ∘_ ]");
      accepts (lift "[_,_] (left ∘_) (right ∘_)");
      accepts (lift "[ (λ f → left ∘ f) , (λ g → right ∘ g) ]");
      rejects (lift "[ right ∘_ , left ∘_ ]") "!=<";
      rejects (lift "[ _∘_ left , _∘_ right ]") "!=<");
  it "should check an overloaded constructor section after its result is known"
    (fun () ->
      let prefix =
        {|
data Numbers : Set where
  _∙_ : ℕ → ℕ → Numbers

data WithFlag : Set where
  _∙_ : Bool → ℕ → WithFlag

congruence : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
congruence f refl = refl
|}
      in
      accepts
        (prefix
       ^ {|
number-section : ∀ {x y : ℕ} → x ≡ y → _≡_ {A = Numbers} (3 ∙ x) (3 ∙ y)
number-section equality = congruence (3 ∙_) equality

compute : number-section {4} refl ≡ refl
compute = refl
|}
        );
      rejects
        (prefix
       ^ {|
invalid : ∀ {x y : ℕ} → x ≡ y → _≡_ {A = Numbers} (3 ∙ x) (3 ∙ y)
invalid equality = congruence (true ∙_) equality
|}
        )
        "Bool !=< Nat");
  it "should keep a partial congruence section in scope until it is checked"
    (fun () ->
      let congruence =
        {|
cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl
|}
      in
      accepts
        (congruence
       ^ {|
prepend : (f g : ℕ → ℕ) (x : ℕ) (ys : List ℕ) →
  f x ≡ g x → (f x ∷ ys) ≡ (g x ∷ ys)
prepend f g x ys = cong (_∷ _)

computed : prepend suc suc 1 (3 ∷ []) refl ≡ refl
computed = refl
|}
        );
      rejects
        (congruence
       ^ {|
prepend : (ys : List ℕ) → 1 ≡ 2 → (1 ∷ ys) ≡ (2 ∷ ys)
prepend ys = cong (_∷ _)
|}
        )
        "unsolved metavariable");
  it "should infer an overload from typed names in visible arguments" (fun () ->
      accepts
        {|
data Left : Set where
  wrap : ℕ → Left
data Right : Set where
  wrap : Bool → Right

known : ℕ
known = 3

inferred = wrap known

module Values where
  open import Agda.Builtin.Unit using (⊤)
  hidden : {unit : ⊤} → ℕ
  hidden = 4

qualified = wrap Values.hidden

module Local (n : ℕ) where
  same : wrap n ≡ wrap n
  same = refl

variable n : ℕ

generalized : wrap n ≡ wrap n
generalized = refl

data First : Set where
  pair : {k : ℕ} → ℕ → Bool → First
data Second : Set where
  pair : ℕ → ℕ → Second

flag : Bool
flag = true

with-hidden = pair {k = 0} known flag
|});
  it
    "should propagate a rigid head through nested unary constructors in a trial"
    (fun () ->
      let source domain extra number =
        {|
data A : Set where
  az : A
  step : A → A
data B : Set where
  bz : B
  step : |}
        ^ domain
        ^ {| → B
record Flag (T : Set) : Set where
  field tag : ℕ
dispatch : {T : Set} → T → ⦃ Flag T ⦄ → ℕ
dispatch _ ⦃ f ⦄ = Flag.tag f
instance
  left : Flag A
  left .Flag.tag = zero
  right : Flag B
  right .Flag.tag = suc zero
|}
        ^ extra
        ^ {|
chosen : ℕ
chosen = dispatch (step (step az))
result : chosen ≡ |}
        ^ number ^ "\nresult = refl\n"
      in
      accepts (source "B" "" "zero");
      rejects (source "B" "" "suc zero") "!=<";
      rejects (source "A" "" "zero") "candidates left, right";
      let other = "  other : Flag A\n  other .Flag.tag = suc zero\n" in
      rejects (source "B" other "zero") "candidates left, other");
  it "should use later operands to resolve constructors inside a pair"
    (fun () ->
      accepts
        {|
open import Agda.Builtin.Sigma

data Fin : ℕ → Set where
  zero : {n : ℕ} → Fin (suc n)
  suc : {n : ℕ} → Fin n → Fin (suc n)

first : {A B : Set} → Σ A (λ _ → B) → A → A
first (a , _) _ = a

second : {A B : Set} → Σ A (λ _ → B) → A → B
second (_ , b) _ = b

one : Fin 1
one = zero

raise : Fin 1 → Fin 2
raise = suc

selected : Bool
selected = second (zero , true) one

constant : first (zero , true) one ≡ one
constant = refl

function : first (suc , true) raise one ≡ raise one
function = refl
|});
  it "should use the result after a named implicit before a pattern lambda"
    (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let source argument last =
        {|
choose : ∀ {ℓ} {A B : Set ℓ} → (A → B) → A → List B
choose f x = f x ∷ []
test : List (Bool → Bool)
test = choose {|}
        ^ argument ^ " = Bool} (λ { x false → x ; x true → " ^ last
        ^ " }) true\n"
      in
      accepts ~options (source "A" "false");
      rejects ~options (source "A" "[]") "!=< Bool";
      rejects ~options (source "X" "false") "unexpected hidden argument");
  it "should use the result after a named implicit before a nested application"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source name point =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
record Box : Set₁ where
  field
    A : Set
    H : A → A → Set
open Box
postulate
  P R : Nat → Box → Box → Set
  mk : {n : Nat} {B C : Box} → (f : A B → A C) →
       ({u v : A B} → H B u v → H C (f u) (f v)) → P n B C
  total : {j : Nat} {n : Nat} {B C : Box} → P n B C → R j B C
line : (f : I → Nat) → f i0 ≡ f i1
line f i = f i
x : Box
x .A = Nat
x .H u v = u ≡ v
test : R zero x x
test = total {|}
        ^ name ^ " = zero} (mk (λ a → a) λ {u} {v} p → line λ i → p " ^ point
        ^ ")\n"
      in
      accepts ~bare:true ~options (source "n" "i");
      rejects ~bare:true ~options (source "n" "i0") "!=< PathP";
      rejects ~bare:true ~options (source "n" "zero") "Nat !=< I";
      rejects ~bare:true ~options (source "z" "i") "unexpected hidden argument")
