let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "synonyms" @@ fun it ->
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

  let orders =
    {|
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} (m≤n : m ≤ n) → suc m ≤ suc n
_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n
pattern z<s {n} = s≤s (z≤n {n})
pattern s<s {m} {n} m<n = s≤s {m} {n} m<n
pattern sz<ss {n} = s<s (z<s {n})
|}
  in
  it "should ensure that a synonym is a pattern and a value" (fun () ->
      accepts
        (decisions
       ^ {|
isYes : {A : Set} → Dec A → Bool
isYes (yes _) = true
isYes (no _) = false
dec0 : (n : ℕ) → Dec (n ≡ 0)
dec0 zero = yes refl
dec0 (suc n) = no λ ()
a : isYes (dec0 0) ≡ true
a = refl
b : does (dec0 3) ≡ false
b = refl
c : ∀ {A : Set} (x : A) → yes x ≡ (true because ofʸ x)
c x = refl
|}
        );
      (* Without parameters it is a name for a pattern; with holes in its name
     it is used like an operator. *)
      accepts
        {|
pattern two = suc (suc zero)
a : two + two ≡ 4
a = refl
f : ℕ → Bool
f two = true
f _ = false
b : f 2 ≡ true
b = refl
pattern [_] x = suc x
g : ℕ → ℕ
g [ x ] = x
g zero = 0
c : [ 3 ] ≡ 4
c = refl
d : g [ 5 ] ≡ 5
d = refl
|});
  it "should insert hidden binders in partially applied synonyms" (fun () ->
      let declarations =
        {|
open import Agda.Builtin.Unit
data T : Set where
  box : ℕ → T
pattern up n = box (suc n)
|}
      in
      accepts ~options:"{-# OPTIONS --cubical #-}\n"
        (declarations
       ^ {|
lift : ℕ → {{u : ⊤}} → T
lift = up
test : lift 1 {{tt}} ≡ box 2
test = refl
|}
        );
      rejects ~options:"{-# OPTIONS --erasure #-}\n"
        (declarations ^ "bad : (@0 n : ℕ) → T\nbad = up\n")
        "[VariableIsErased]";
      rejects ~options:"{-# OPTIONS --erasure #-}\n"
        (declarations ^ "bad : (@0 n : ℕ) → {{u : ⊤}} → T\nbad = up\n")
        "[VariableIsErased]";
      rejects (declarations ^ "bad : .ℕ → T\nbad = up\n") "irrelevant");
  it "should merge synonyms with the same shape after parameter renaming"
    (fun () ->
      accepts
        {|
module Left where
  data Box : Set where
    left : ℕ → Box
  pattern wrapped x = left x

module Right where
  data Box : Set where
    right : ℕ → Box
  pattern wrapped y = right y

open Left using (wrapped)
open Right using (wrapped)

data Here : Set where
  here : ℕ → Here
pattern wrapped z = here z

unleft : Left.Box → ℕ
unleft (wrapped x) = x

unright : Right.Box → ℕ
unright (wrapped y) = y

unhere : Here → ℕ
unhere (wrapped z) = z

law : unleft (wrapped 1) + unright (wrapped 2) + unhere (wrapped 3) ≡ 6
law = refl
|});
  it "should reject different overload shapes when the synonym is used"
    (fun () ->
      let definitions =
        {|
data Pair : Set where
  pair : ℕ → ℕ → Pair
pattern both x y = pair x y
pattern both u v = pair v u
|}
      in
      accepts definitions;
      rejects (definitions ^ "bad : Pair\nbad = both 1 2\n") "different shapes";
      rejects
        (definitions ^ "bad : Pair → ℕ\nbad (both x y) = x\n")
        "different shapes");
  it "should check each nested overload against its expected type" (fun () ->
      rejects
        {|
data Leaf : Set where
  a b : Leaf
data Left : Set where
  left : Leaf → Left
data Right : Set where
  right : Leaf → Right
pattern both = left a
pattern both = right b
bad : Left
bad = both
|}
        "ambiguous constructor");
  it "should accept a repeated implicit label in a synonym declaration"
    (fun () ->
      accepts
        {|
data D : Set where
  c : {b : Bool} → D
pattern yes {label = label} = c {label}
d : D
d = yes {label = true}
test : D → Bool
test (yes {label = a}) = a
|});
  it "should ensure that hidden parameters may be left out" (fun () ->
      accepts
        (orders
       ^ {|
a : 0 < 1
a = z<s
b : 1 < 2
b = s<s z<s
c : 1 < 2
c = sz<ss
d : 0 < 1
d = z<s {0}
pred : ∀ {m n} → suc m < suc n → m < n
pred (s<s m<n) = m<n
named : ∀ {m n} → suc m < suc n → m < n
named (s<s {m} {n} p) = p
one : ∀ {n} → 0 < suc n → ℕ
one (z<s {n}) = n
e : one (z<s {7}) ≡ 7
e = refl
|}
        );
      rejects
        (orders ^ "k : ∀ {n} → 0 < suc n\nk = z<s {m = 3}\n")
        "the pattern synonym z<s is given too many arguments");
  it
    "should ensure that the right side is built from constructors and \
     parameters" (fun () ->
      rejects "pattern oops x = suc y\n"
        "y is neither a constructor nor a parameter of the pattern synonym oops";
      rejects "pattern oops x = zero\n"
        "the parameter x of the pattern synonym oops is not used";
      (* [_+_] is no constructor, so [+] is not an operator part here. *)
      rejects "pattern twice x = x + x\n"
        "only a constructor can be applied to arguments in a pattern";
      accepts
        "pattern both x = suc x\n\
         pattern both x = suc x\n\
         law : both 2 ≡ 3\n\
         law = refl\n";
      (* A synonym is one from its declaration on; before it the name is a
     variable, which matches everything. *)
      accepts
        {|f : ℕ → ℕ
f two = 1
f _ = 0
pattern two = suc (suc zero)

before : f 0 ≡ 1
before = refl
|});
  it "should ensure that a synonym means what it meant where it was declared"
    (fun () ->
      let lib =
        ( "Lib",
          {|module Lib where
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
data Tree : Set where
  leaf : Tree
  node : Tree → ℕ → Tree → Tree
pattern single n = node leaf n leaf
|}
        )
      in
      (* The constructors need not be in scope where the synonym is used, and a
     name that means something else there does not change it. *)
      accepts ~modules:[ lib ]
        {|
open import Lib using (Tree; single)
leaf : ℕ
leaf = 0
value : Tree → ℕ
value (single n) = n
value _ = leaf
a : value (single 4) ≡ 4
a = refl
|};
      accepts ~modules:[ lib ]
        "import Lib\n\
         t : Lib.Tree\n\
         t = Lib.single 1\n\
         v : Lib.Tree → ℕ\n\
         v (Lib.single n) = n\n\
         v _ = 0\n");
  let sides =
    {|
data L : Set where
  left : ℕ → L
data R : Set where
  right : ℕ → R
|}
  in
  it "should merge wildcard and literal overloads by position" (fun () ->
      accepts
        (sides
       ^ {|
module A where
  pattern any = left _
  pattern one = left 1
module B where
  pattern any = right _
  pattern one = right 1
open A
open B
f : L → ℕ
f one = 1
f any = 0
g : R → ℕ
g one = 1
g any = 0
a : f (left 1) + g (right 1) + f (left 2) ≡ 2
a = refl
|}
        ));
  it "should reject overloads with different parameters when used" (fun () ->
      List.iter
        (fun (left, right) ->
          rejects
            (sides
            ^ Printf.sprintf
                "module A where\n\
                \  %s\n\
                 module B where\n\
                \  %s\n\
                 open A\n\
                 open B\n\
                 f : L → ℕ\n\
                 f (w x) = x\n"
                left right)
            "has candidates with different shapes")
        [
          ("pattern w x = left x", "pattern w = right zero");
          ("pattern w x = left x", "pattern w {x} = right x");
          ("pattern w = left 1", "pattern w = right 2");
          ("pattern w = left 1", "pattern w = right _");
        ]);
  it "should instantiate absurd synonym patterns at their use" (fun () ->
      accepts
        "data Wrap : Set where\n\
        \  wrap : ⊥ → Wrap\n\
         pattern none = wrap ()\n\
         f : Wrap → ℕ\n\
         f none\n");
  it
    "should reject hidden arguments, repeated parameters, dots, and as-patterns"
    (fun () ->
      rejects "pattern s x = suc x\nf : ℕ → ℕ\nf (s {y}) = y\nf _ = 0\n"
        "the pattern synonym s is given a hidden argument it does not take";
      rejects "pattern s x = suc x\nf : ℕ → ℕ\nf (s y z) = y\nf _ = 0\n"
        "the pattern synonym s is given too many arguments";
      rejects "pattern s x = suc x\nf : ℕ → ℕ\nf s = 0\nf _ = 0\n"
        "the pattern synonym s needs 1 more argument";
      rejects "data P : Set where\n  p : ℕ → ℕ → P\npattern d x = p x x\n"
        "the parameter x is used twice";
      rejects "data P : Set where\n  p : ℕ → ℕ → P\npattern d x = p x .x\n"
        "a dot pattern in a pattern synonym";
      rejects "pattern d = n@zero\n" "an as-pattern in a pattern synonym")
