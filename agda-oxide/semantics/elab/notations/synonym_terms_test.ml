let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "synonym_terms" @@ fun it ->
  it
    "should use the arity of a synonym before checking its enclosing \
     application" (fun () ->
      let source extra result =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data Pattern : Set where
  var : Nat → Pattern
data Term : Set where
  var : Nat → Nat → Term
%s
pattern plain n = var n 0
use : {A : Set} → A → A
use f = f
result : %s
result = (use plain) 1
|}
          extra result
      in
      accepts ~bare:true
        (source "" "Term" ^ "ok : result ≡ var 1 0\nok = refl\n");
      rejects ~bare:true (source "" "Pattern") "Term !=< Pattern";
      rejects ~bare:true
        (source "data Other : Set where\n  var : Nat → Nat → Other" "Term")
        "the pattern synonym plain needs 1 more argument");
  it
    "should check named fields in telescope order with their declared \
     visibility" (fun () ->
      let source =
        {|
record Box : Set where
  constructor box
  field
    x y : ℕ
    {same} : x ≡ y

pattern both i j p = record { same = p ; y = j ; x = i }
value : Box
|}
      in
      accepts
        (source
       ^ {|
value = both zero zero refl
proof : Box.same value ≡ refl
proof = refl
|}
        );
      rejects (source ^ "value = both zero (suc zero) refl\n") "!=<");
  it "should let a dependent application determine a synonym's constructor"
    (fun () ->
      let source other =
        {|
module test where
data B : Set where
  yes : B
data R : Set where
  step : B → R
data S : Set where
  step : |}
        ^ other
        ^ {|
pattern wrap x = step x
app : {A : Set} {P : A → Set} → ((x : A) → P x) → (x : A) → P x
app f x = f x
|}
      in
      let ambiguous = source "B → S" in
      let closed = "f : R\nf = app wrap yes\n" in
      accepts ~bare:true (ambiguous ^ "f : B → R\nf x = app wrap x\n");
      accepts ~bare:true (source "S" ^ closed);
      rejects ~bare:true (ambiguous ^ closed) "ambiguous constructor";
      rejects ~bare:true
        (ambiguous ^ "f : B → B\nf x = app wrap x\n")
        "no constructor of this name builds B");
  it "should delay a fully applied synonym under dependent application"
    (fun () ->
      let source =
        {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
data R : Set where
  mk : Nat → Nat → R
data S : Set where
  mk : Bool → Nat → S
pattern wrap x = mk x 0
infixr -1 _$_
_$_ : {A : Set} {P : A → Set} → ((x : A) → P x) → (x : A) → P x
f $ x = f x

const : {A B : Set} → A → B → A
const x y = x
id : {A : Set} → A → A
id x = x
read : (Nat → R) → Nat
read f with f 0
... | mk x _ = x
|}
      in
      let call x =
        source ^ "test : Nat → Nat\ntest n = read (const $ id $ wrap " ^ x
        ^ ")\n"
      in
      accepts ~bare:true (call "n" ^ "proof : test 7 ≡ 7\nproof = refl\n");
      rejects ~bare:true (call "true") "Bool !=< Nat";
      rejects ~bare:true
        (source ^ "test = id $ wrap 1\n")
        "ambiguous constructor");
  it "should let a fold result determine the constructor under a synonym"
    (fun () ->
      let fold =
        {|
data Term : Set where
  con : ℕ → List Term → Term
data Pat : Set where
  con : ℕ → List Pat → Pat
pattern empty n = con n []
pattern both x xs = con zero (x ∷ xs ∷ [])
fold : {A B : Set} → (A → B → B) → B → List A → B
fold step base xs = base
|}
      in
      let body = "collect = fold (λ x xs → both x xs) (empty zero)\n" in
      let result = fold ^ "collect : List Term → Term\n" in
      accepts
        (result ^ body ^ "check : collect [] ≡ Term.con zero []\ncheck = refl\n");
      rejects
        (result ^ "collect = fold (λ x xs → both x xs) (empty true)\n")
        "Bool !=< Nat";
      rejects
        (fold
       ^ "collect : List ℕ → Bool\ncollect = fold (λ x xs → xs) (empty zero)\n"
        )
        "no constructor of this name builds Bool";
      rejects (fold ^ body) "ambiguous constructor");
  it "should resolve an overloaded synonym from a later use of a local"
    (fun () ->
      let source =
        {|
record R : Set where
  constructor pack
  field a b c : ℕ
data Wrap : Set where
  pack : Bool → R → Wrap
pattern build w x y z = pack w (pack x y z)
take : Wrap → ℕ
take (pack w (pack x y z)) = y
|}
      in
      let local = "test : ℕ → ℕ\ntest x = let t = build true 0 x 2 in " in
      accepts
        (source ^ local ^ "(let x = 0 in take t)\n"
       ^ "ok : (n : ℕ) → test n ≡ n\nok n = refl\n");
      accepts
        (source ^ "test : ℕ → Wrap\ntest = let t = build true 0 1 in t\n"
       ^ "ok : take (test 2) ≡ 1\nok = refl\n");
      rejects (source ^ local ^ "0\n") "ambiguous constructor";
      rejects
        (source ^ "bad : ℕ\nbad = let t = build true 0 false 2 in take t\n")
        "Bool !=< Nat");
  it "should use the result of cong to choose a synonym constructor" (fun () ->
      let prefix =
        {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

data Vec (A : Set) : Nat → Set where
  [] : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

pattern _⁰ xs = false ∷ xs

cong : {A B : Set} (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
cong f refl = refl
|}
      in
      let lift domain left right =
        prefix ^ "lift : " ^ domain ^ " → xs ≡ ys → (" ^ left ^ " ∷ xs) ≡ ("
        ^ right ^ " ∷ ys)\nlift xs ys p = cong _⁰ p\n"
      in
      let vectors = "∀ {n} (xs ys : Vec Bool n)" in
      accepts ~bare:true
        (lift vectors "false" "false"
        ^ "ok : ∀ {n} (xs : Vec Bool n) → lift xs xs refl ≡ refl\n\
           ok xs = refl\n");
      accepts ~bare:true (lift "(xs ys : List Bool)" "false" "false");
      rejects ~bare:true (lift vectors "false" "true") "false ∷";
      rejects ~bare:true
        (lift "∀ {n} (xs ys : Vec Nat n)" "zero" "zero")
        "Bool !=< Nat";
      rejects ~bare:true
        (prefix
       ^ {|
forget : {A B : Set} → (A → B) → Nat
forget f = zero
bad : Nat
bad = forget _⁰
|}
        )
        "ambiguous constructor");
  it "should check a constructor synonym as the subject of an action" (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source argument =
        {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero)
Fn : Bool → Set → Set → Set
Fn true X Y = X → Y
Fn false X Y = Y
record Act (b : Bool) (G X Y : Set) : Set where
  field _#_ : G → Fn b X Y
open Act ⦃ ... ⦄
instance
  app : {X Y : Set} → Act true (X → Y) X Y
  app .Act._#_ f x = f x
data Box : Set where
  box : Nat → Box
pattern wrap x = box x
test : Box
test = wrap # |}
        ^ argument ^ "\n"
      in
      accepts ~bare:true ~options (source "zero");
      rejects ~bare:true ~options (source "true") "Nat");
  let decisions =
    {|
data Reflects (A : Set) : Bool → Set where
  ofʸ : A → Reflects A true
  ofⁿ : (A → ⊥) → Reflects A false
infix 2 _because_
record Dec (A : Set) : Set where
  constructor _because_
  field
    does : Bool
    proof : Reflects A does
open Dec
pattern yes a = true because ofʸ a
pattern no ¬a = false because ofⁿ ¬a
|}
  in
  it "should ensure that a synonym without all its arguments is a function"
    (fun () ->
      accepts
        (decisions
       ^ {|
mk : {A : Set} → A → Dec A
mk = yes
a : mk 3 ≡ yes 3
a = refl
|});
      (* Its type comes from where it is used. *)
      rejects
        (decisions ^ "bad : {A : Set} → A → Dec A\nbad = no\n")
        "A !=< A → ⊥";
      rejects (decisions ^ "x = yes\n")
        "the pattern synonym yes needs all of its arguments where its type is \
         not known";
      rejects
        (decisions ^ "f : {A : Set} → Dec A → Bool\nf yes = true\nf _ = false\n")
        "the pattern synonym yes needs 1 more argument");
  it "should check both endpoints of an omitted interval argument" (fun () ->
      let segment =
        {|
{-# OPTIONS --cubical --safe #-}
module test where
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
data Segment : Set where
  tip : Bool → Segment
  side : (b : Bool) → tip b ≡ tip true
pattern step b i = side b i
|}
      in
      let path result =
        segment ^ "p : (b : Bool) → " ^ result ^ "\np b = step b\n"
      in
      accepts ~bare:true (path "tip b ≡ tip true");
      accepts ~bare:true
        (segment ^ "p : (b : Bool) → tip b ≡ tip true\np = step\n");
      rejects ~bare:true
        (path "tip false ≡ tip true")
        "tip b != tip false of type Segment";
      rejects ~bare:true
        (path "tip b ≡ tip false")
        "tip true != tip false of type Segment");
  it "should ensure that arguments are checked where the constructors put them"
    (fun () ->
      (* The absurd function gets its type from the constructor it is given
     to, and a wildcard on the right side is inferred. *)
      accepts
        (decisions
       ^ {|
none : Dec ⊥
none = no λ ()
some : Dec ℕ
some = yes 0
pattern certainly a = _ because ofʸ a
sure : Dec ℕ
sure = certainly 1
a : does sure ≡ true
a = refl
|}
        );
      rejects (decisions ^ "bad : Dec ℕ\nbad = yes true\n") "Bool !=< Nat";
      rejects
        (decisions ^ "bad : Dec ℕ\nbad = yes 1 2\n")
        "the pattern synonym yes is given too many arguments");
  it "should ensure that literal synonyms are checked and inferred" (fun () ->
      accepts
        {|
pattern three = 3
t : ℕ
t = three
u = three
v : u ≡ 3
v = refl
|};
      rejects "pattern three = 3\nt : Bool\nt = three\n" "Nat !=< Bool";
      rejects ~bare:true "module test where\npattern c = 'a'\nx = c\n"
        "the literal type is unavailable";
      rejects ~bare:true
        "module test where\n\
         data T : Set where\n\
        \  t : T\n\
         pattern c = 'a'\n\
         x : T\n\
         x = c\n"
        "the literal type is unavailable");
  it "should ensure that only constructor and literal synonyms are inferred"
    (fun () ->
      rejects "pattern w = _\nx = w\n"
        "the type of the pattern synonym w cannot be inferred here";
      rejects "pattern i a = a\nx = i 1\n"
        "the type of the pattern synonym i cannot be inferred here");
  it "should count every missing argument against a non-function type"
    (fun () ->
      rejects
        (decisions
       ^ "pattern both a b = b because ofʸ a\nbad : Dec ℕ\nbad = both\n")
        "the pattern synonym both needs 2 more arguments to have the type");
  it "should keep a copied constructor's module arguments" (fun () ->
      let source proof =
        {|
module Tree (Op : Set) (arity : Op → Set) where
  data T : Set where
    leaf : Op → T
    node : (o : Op) → (arity o → T) → T
module Use where
  open Tree ℕ (λ _ → Bool) public
  pattern zeroth M = node 0 M
  pattern end = leaf 0
open Use
injective : ∀ {M N} → zeroth M ≡ zeroth N → M ≡ N
injective refl = refl
closed : end ≡ |}
        ^ proof ^ {|
closed = refl
|}
      in
      accepts (source "end");
      accepts (source "leaf 0");
      rejects (source "leaf 1") "!=<")
