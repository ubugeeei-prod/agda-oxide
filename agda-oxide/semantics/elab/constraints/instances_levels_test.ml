let accepts, rejects = Source_cases.(accepts, rejects)

let eliminators overlap =
  Printf.sprintf
    {|
open import Agda.Primitive using (Level; _⊔_; lsuc)
record C {a} (A : Set a) m : Set (a ⊔ lsuc m) where
  field
    Arg : Set m
    run : Arg → A
open C
instance
  fallback : ∀ {a} {A : Set a} → C A a
  fallback .Arg = _
  fallback .run x = x
  {-# INCOHERENT fallback #-}
  fun : ∀ {a b m} {A : Set a} {P : A → Set b}
    → ⦃ r : {x : A} → C (P x) m ⦄ → C ((x : A) → P x) (a ⊔ m)
  fun ⦃ r ⦄ .Arg = ∀ x → r {x} .Arg
  fun ⦃ r ⦄ .run f x = r .run (f x)
%s
|}
    overlap

let boxed_eliminators overlap =
  eliminators overlap
  ^ {|
data Box {a} (A : Set a) : Set a where
  box : A → Box A
instance
  boxed : ∀ {a b m} {A : Set a} {P : Box A → Set b}
    → ⦃ r : C ((x : A) → P (box x)) m ⦄ → C ((x : Box A) → P x) m
  boxed ⦃ r ⦄ .Arg = r .Arg
  boxed ⦃ r ⦄ .run f (box x) = r .run f x
recall : ∀ {a b m} {A : Set a} {B : Set b}
  → ⦃ r : C (A → B) m ⦄ → r .Arg → A → B
recall ⦃ r ⦄ = r .run
|}

let register it =
  it "should resolve a function action through a generalized record projection"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source receiver =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma
open import Agda.Primitive
data Mode : Set where
  plain other : Mode
Fun : Mode → Set → Set → Set
Fun plain A B = A → B
Fun other A B = B
record Action (m : Mode) (A B C : Set) : Set where
  field act : A → Fun m B C
open Action ⦃ ... ⦄
record Obj : Set₁ where
  no-eta-equality
  field carrier : Set
open Obj
record Notation (A : Set₁) : Set₁ where
  field Hom : A → A → Set
open Notation ⦃ ... ⦄
record Map (P Q : Obj) : Set where
  no-eta-equality
  field run : carrier P → carrier Q
private variable P Q : Obj
postulate fixed : Obj
instance
  maps : Notation Obj
  maps .Notation.Hom = Map
  app : Action plain (Hom %s Q) (carrier %s) (carrier Q)
  app .Action.act = Map.run
postulate
  R : {A : Set} → A → Set
  test : (x : carrier P) → Σ (Hom P Q) (λ f → R {carrier Q} (act f x))
|}
          receiver receiver
      in
      accepts ~bare:true ~options (source "P");
      rejects ~bare:true ~options (source "fixed") "No instance of type Action");
  it "should compare a relation at both fresh indices with its required result"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source candidates =
        {|
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive using (Level; _⊔_; lsuc)
record Refl {a ℓ} {A : Set a} (R : A → A → Set ℓ) : Set (a ⊔ ℓ) where
  no-eta-equality
  field point : ∀ {x} → R x x
instance
  path : ∀ {a} {A : Set a} → Refl {A = A} _≡_
  path .Refl.point {x} i = x
postulate
  act : ∀ {a ℓ} {A : Set a} {R : A → A → Set ℓ} ⦃ r : Refl R ⦄ {x y : A} → x ≡ y → R x y
private variable
  u : Level
  A : Set u
  x y : A
record Order (a ℓ : Level) : Set (lsuc (a ⊔ ℓ)) where
  no-eta-equality
  field
    Ob : Set a
    Le : Ob → Ob → Set ℓ
    unit : Le x x
|}
        ^ candidates ^ {|
  cast : x ≡ y → Le x y
  cast = act
|}
      in
      accepts ~bare:true ~options
        (source
           {|
  instance
    local : Refl Le
    local .Refl.point = unit
|});
      rejects ~bare:true ~options (source "") "No instance of type Refl");
  it "should distinguish interval families from constant path instances"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source pragma same line =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
open import Agda.Primitive.Cubical using (I; i0; i1)
open import Agda.Builtin.Bool using (Bool; false; true)
record Tag {a} (A : Set a) : Set where
  field bit : Bool
open Tag ⦃ ... ⦄
instance
  same : ∀ {a} {A : Set a} {x y : A} → Tag (x ≡ y)
  same .Tag.bit = true
%s
  line : ∀ {a} {A : I → Set a} {x : A i0} {y : A i1} → Tag (PathP A x y)
  line .Tag.bit = false
check : ∀ {a} {A : Set a} {x y : A} → bit {A = x ≡ y} ≡ %s
check i = %s
checkP : ∀ {a} {A : I → Set a} {x : A i0} {y : A i1} → bit {A = PathP A x y} ≡ %s
checkP i = %s
|}
          pragma same same line line
      in
      let overlap = "  {-# OVERLAPPING same #-}" in
      accepts ~bare:true ~options (source overlap "true" "false");
      rejects ~bare:true ~options (source overlap "false" "false") "endpoint i0";
      rejects ~bare:true ~options (source overlap "true" "true") "endpoint i0";
      rejects ~bare:true ~options (source "" "true" "false")
        "Resolve instance argument");
  it "should distinguish a path endpoint from an inner function binder"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source goal tag =
        Printf.sprintf
          {|open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Cubical.Path using (_≡_)
record C (A : Set) : Set where
  no-eta-equality
  field tag : Bool
open C ⦃ ... ⦄
instance
  arrow : {A B : Set} → C (A → B)
  arrow .C.tag = false
  {-# OVERLAPPABLE arrow #-}
  dep : {A : Set} {B : A → Set} → C ((a : A) → B a)
  dep .C.tag = true
  {-# OVERLAPPABLE dep #-}
neg : Bool → Bool
neg true = false
neg false = true
postulate Empty : Set
chosen : tag {A = %s} ≡ %s
chosen i = %s
|}
          goal tag tag
      in
      let dependent = "(x y : Bool) → (x ≡ y → Empty) → x ≡ neg y" in
      let constant = "Bool → (y : Bool) → (true ≡ y → Empty) → true ≡ neg y" in
      accepts ~bare:true ~options (source dependent "true");
      accepts ~bare:true ~options (source "(x y : Bool) → neg x ≡ neg y" "true");
      accepts ~bare:true ~options (source constant "false");
      rejects ~bare:true ~options (source dependent "false") "endpoint i0";
      rejects ~bare:true ~options (source constant "true") "endpoint i0");
  it "should wake path endpoints before settling a generalized instance"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source extra p =
        Printf.sprintf
          {|open import Agda.Primitive.Cubical using (I; primINeg)
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
record Dual {l} {A B : Set l} (R : A → B → Set l) (S : B → A → Set l) : Set l where
  no-eta-equality
  field rev : {x : A} {y : B} → R x y → S y x
open Dual ⦃ ... ⦄ using (rev)
sym : ∀ {l} {A : Set l} {R : A → A → Set l} ⦃ d : Dual R R ⦄ {x y : A} → R x y → R y x
sym = rev
instance
  dual : ∀ {l} {A : I → Set l} → Dual (λ x y → PathP A x y) (λ x y → PathP (λ i → A (primINeg i)) x y)
  dual .rev p i = p (primINeg i)
%sopen import Agda.Primitive using (Level)
private variable
  l : Level
  S : Set l → Set l
postulate
  act : ∀ {l} (S : Set l → Set l) {X Y : Set l} → X ≡ Y → S X → S Y
  law : {X Y : Set l} (p : X ≡ Y) (t : S Y) → act S %s t ≡ act S %s t
|}
          extra p p
      in
      accepts ~bare:true ~options (source "" "(sym p)");
      rejects ~bare:true ~options (source "" "p") "S !=< S";
      rejects ~bare:true ~options
        (source
           {|  duplicate : ∀ {l} {A : I → Set l} → Dual (λ x y → PathP A x y) (λ x y → PathP (λ i → A (primINeg i)) x y)
  duplicate .rev p i = p (primINeg i)
|}
           "(sym p)")
        "Resolve instance argument of type Dual");
  it "should rank a specialised pair method after matching carrier levels"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let methods overlap =
        boxed_eliminators "  {-# OVERLAPPABLE fun #-}"
        ^ {|
open import Agda.Builtin.Sigma
instance
  pairs : ∀ {a b c m} {A : Set a} {B : A → Set b} {P : (x : A) → B x → Set c}
    → ⦃ r : C ((x : A) (y : B x) → P x y) m ⦄ → C ((z : Σ A B) → P (fst z) (snd z)) m
  pairs ⦃ r ⦄ .Arg = r .Arg
  pairs ⦃ r ⦄ .run f (x , y) = r .run f x y

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
postulate Property : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → Set (a ⊔ b)
Map : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
Map A B = Σ (A → B) Property
instance
  maps : ∀ {a b c} {A : Set a} {B : Set b} {P : Map A B → Set c} → C ((x : Map A B) → P x) _
  maps = fallback
|}
        ^ overlap
      in
      let source overlap argument =
        methods overlap
        ^ {|
case_of_ : ∀ {a b m} {A : Set a} {B : Set b}
  → ⦃ r : C (A → B) m ⦄ → A → r .Arg → B
case x of f = recall f x
test : ∀ {a} {A : Set a} → A → Σ Nat (λ _ → Box (Map A Bool)) → Bool
test x (n , p) = case p of λ q → fst q |}
        ^ argument ^ "\n"
      in
      let overlap = "  {-# OVERLAPPING maps #-}" in
      accepts ~bare:true ~options (source overlap "x");
      rejects ~bare:true ~options (source "" "x") "unsolved constraint";
      rejects ~bare:true ~options (source overlap "true") "Bool !=< A";
      let nested pragma result =
        methods pragma
        ^ {|
test : ∀ {a} → Box (Σ (Set a) (λ X → Σ Nat (λ n → Box (Map X Bool)))) → Box (Set a)
test = recall (λ X n e → box |}
        ^ result ^ ")\n"
      in
      accepts ~bare:true ~options (nested overlap "X");
      rejects ~bare:true ~options (nested "" "X") "unsolved constraint";
      rejects ~bare:true ~options (nested overlap "n") "Nat !=< Set a");
  it "should rank matching record carriers while the method levels wait"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source pragma body =
        {|
open import Agda.Primitive
open import Agda.Builtin.Sigma
record Ext {a} (A : Set a) (r : Level) : Set (a ⊔ lsuc r) where
  field Out : Set r
open Ext
private variable
  a b r s : Level
instance
  fallback : {A : Set a} → Ext A a
  fallback {A = A} .Out = A
|}
        ^ pragma
        ^ {|
  point : {A : Set a} {B : Set b} → ⦃ x : Ext A r ⦄ → ⦃ y : Ext B s ⦄ → Ext (Σ A (λ _ → B)) (r ⊔ s)
  point ⦃ x ⦄ ⦃ y ⦄ .Out = Out x → Out y
postulate
  use : {A : Set a} → ⦃ r : Ext A b ⦄ → Out r → A
test : {A B : Set a} → B → Σ A (λ _ → B)
test {A = A} {B} x = use {A = Σ A (λ _ → B)} (λ y → |}
        ^ body ^ ")\n"
      in
      let fallback = "  {-# INCOHERENT fallback #-}" in
      accepts ~bare:true ~options (source fallback "x");
      rejects ~bare:true ~options (source fallback "y") "A !=< B";
      rejects ~bare:true ~options (source "" "x") "unsolved constraint");
  it "should retry a single carrier join before ranking a record method"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source pragma body =
        {|
open import Agda.Primitive
record Box {a b} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  field run : A → B
record Ext {a} (A : Set a) (r : Level) : Set (a ⊔ lsuc r) where
  field Out : Set r
open Ext
private variable
  a b c : Level
instance
  fallback : {A : Set a} → Ext A a
  fallback {A = A} .Out = A
|}
        ^ pragma
        ^ {|
  point : {A : Set a} {B : Set b} → ⦃ t : Ext B c ⦄ → Ext (Box A B) (a ⊔ c)
  point {A = A} ⦃ t ⦄ .Out = A → Out t
postulate
  use : {A : Set a} → ⦃ r : Ext A b ⦄ → Out r → A
test : {A : Set a} {B : Set b} → B → Box A B
test {A = A} {B} x = use {A = Box A B} (λ y → |}
        ^ body ^ ")\n"
      in
      let fallback = "  {-# INCOHERENT fallback #-}" in
      accepts ~bare:true ~options (source fallback "x");
      rejects ~bare:true ~options (source fallback "y") "A !=< B";
      rejects ~bare:true ~options (source "" "x") "unsolved constraint");
  it "should infer local domains without choosing ambiguous evidence" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let prefix =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat using (Nat)
Act : Bool → Set
Act true = Nat → Nat
Act false = Nat
record Map (b : Bool) (F : Set) : Set where
  infixl 30 _#_
  field _#_ : F → Act b
open Map ⦃ ... ⦄
instance
  mb : Map true Bool
  mb ._#_ _ n = n
|}
      in
      let source extra =
        prefix ^ extra
        ^ {|postulate
  P : Nat → Nat → Set
test : (F G : Bool) → Set
test F G = ∀ x y → P (F # x) (G # y)
|}
      in
      accepts ~options ~bare:true (source "");
      rejects ~options ~bare:true
        (source
           "  other : Map true Bool\n  other ._#_ _ n = Agda.Builtin.Nat.zero\n")
        "candidates mb, other";
      let projected carrier =
        prefix
        ^ {|
record View (A : Set) : Set₁ where
  field El : A → Set
open View ⦃ ... ⦄
instance
  view : View Bool
  view .El _ = |}
        ^ carrier
        ^ {|
postulate
  P : Nat → Nat → Set
test : (F : Bool) → Set
test F = ∀ {n} (x : El F) → P (F # x) n
|}
      in
      accepts ~options ~bare:true (projected "Nat");
      rejects ~options ~bare:true (projected "Bool") "Bool !=< Nat");
  it "should use the common index after a generalized projection" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source argument =
        {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Primitive using (Level; lsuc)
record View (a : Level) : Set (lsuc a) where
  field El : Set a → Set a
open View ⦃ ... ⦄
data Box {a} (X : Set a) : Set a where
  box : X → Box X
Fn : Bool → Set → Set
Fn true X = X → Bool
Fn false X = Bool
record Act {a} (b : Bool) (F : Set a) (X : Set) : Set a where
  field _#_ : F → Fn b X
open Act ⦃ ... ⦄
instance
  view : ∀ {a} → View a
  view .El X = Box X
  first : ∀ {a} {X : Set a} → Act true (Box X) Bool
  first ._#_ _ y = y
  second : ∀ {a} {X : Set a} → Act true (Box X) Nat
  second ._#_ _ y = false
private variable
  a : Level
postulate
  P : Bool → Set
  law : {X : Set a} (f : El X) → P (f # |}
        ^ argument ^ ")\n"
      in
      accepts ~bare:true ~options (source "true");
      accepts ~bare:true ~options (source "zero");
      rejects ~bare:true ~options (source "X") "No instance of type Act");
  it "should rank a dependent pair method under an outer eliminator" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source overlap result =
        boxed_eliminators overlap
        ^ {|
open import Agda.Builtin.Sigma
instance
  pairs : ∀ {a b c m} {A : Set a} {B : A → Set b} {P : (x : A) → B x → Set c}
    → ⦃ r : C ((x : A) (y : B x) → P x y) m ⦄ → C ((z : Σ A B) → P (fst z) (snd z)) m
  pairs ⦃ r ⦄ .Arg = r .Arg
  pairs ⦃ r ⦄ .run f (x , y) = r .run f x y

apply : ∀ {a b m} {A : Set a} {P : A → Set b}
  → ⦃ r : C ((x : A) → P x) m ⦄ → r .Arg → (x : A) → P x
apply ⦃ r ⦄ = r .run

test : ∀ {a b c} {A : Set a} {B : A → Set b} {P : Box (Σ A B) → Set c}
  → (∀ x y → P (box (x , y))) → (z : Box (Σ A B)) → Box (P z)
test {P = P} f = apply {P = λ z → Box (P z)} (λ x y → box (f x |}
        ^ result ^ "))\n"
      in
      let overlap = "  {-# OVERLAPPABLE fun #-}" in
      accepts ~bare:true ~options (source overlap "y");
      rejects ~bare:true ~options (source overlap "x") "A !=< B x";
      rejects ~bare:true ~options (source "" "y") "unsolved constraint");
  it "should compare the surviving slots under a split" (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source result =
        eliminators "  {-# OVERLAPPABLE fun #-}"
        ^ {|
recall : ∀ {a b m} {A : Set a} {B : Set b}
  → ⦃ r : C (A → B) m ⦄ → r .Arg → A → B
recall ⦃ r ⦄ = r .run
data Token : Set where
  tok : Token
test : ∀ {a b} {A : Set a} {B : Set b} → Token → (A → B) → A → B
test tok = recall (λ f x → |}
        ^ result ^ ")\n"
      in
      accepts ~bare:true ~options (source "f x");
      rejects ~bare:true ~options (source "x") "A !=< B");
  it "should rank nested method levels before checking the lambda" (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source overlap result =
        boxed_eliminators overlap
        ^ {|
test : ∀ {a b c} {A : Set a} {B : Set b} {D : Set c} → Box (B → D) → Box (A → B) → Box A → D
test = recall (λ g f x → |}
        ^ result ^ ")\n"
      in
      let overlap = "  {-# OVERLAPPABLE fun #-}" in
      accepts ~bare:true ~options (source overlap "g (f x)");
      rejects ~bare:true ~options (source "" "g (f x)") "unsolved constraint";
      rejects ~bare:true ~options (source overlap "f x") "B !=< D");
  it "should rank a local method over an overlappable function instance"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source local overlap =
        eliminators overlap
        ^ Printf.sprintf
            {|
use : ∀ {a b m} {A : Set a} {P : A → Set b}
  → ⦃ r : C ((x : A) → P x) m ⦄ → r .Arg → (x : A) → P x
use ⦃ r ⦄ = r .run
test : ∀ {a b m} {A : Set a} (x : A) (P : A → Set b)
  → ⦃ %s : C ((x : A) → P x) m ⦄ → r .Arg → P x
test x P f = use f x
|}
            local
      in
      let overlap = "  {-# OVERLAPPABLE fun #-}" in
      accepts ~bare:true ~options (source "r" overlap);
      rejects ~bare:true ~options (source "r s" overlap)
        "Resolve instance argument";
      rejects ~bare:true ~options (source "r" "") "Resolve instance argument");
  it "should rank a global eliminator over the general function instance"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source overlap result =
        boxed_eliminators overlap
        ^ {|
test : ∀ {a} {A : Set a} → Box A → A
test = recall (λ x → |}
        ^ result ^ ")\n"
      in
      let overlap = "  {-# OVERLAPPABLE fun #-}" in
      accepts ~bare:true ~options (source overlap "x");
      rejects ~bare:true ~options (source "" "x") "unsolved constraint";
      rejects ~bare:true ~options (source overlap "box x") "!=< A");
  it "should recover an eta record from both projected fields of an instance"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source family =
        {|open import Agda.Primitive using (Level; lsuc; _⊔_; Setω)
open import Agda.Builtin.Sigma using (Σ)
record Container (s p : Level) : Set (lsuc (s ⊔ p)) where
  field
    Shape : Set s
    Position : Shape → Set p
open Container
record Action (u : Level → Level) (F : {a : Level} → Set a → Set (u a)) : Setω where
  field act : {a : Level} {A : Set a} → F A → F A
open Action ⦃ ... ⦄
record Law (u : Level → Level) (F : {a : Level} → Set a → Set (u a)) ⦃ _ : Action u F ⦄ : Setω where
private variable
  s p : Level
  C : Container s p
interpret : Container s p → {a : Level} → Set a → Set (s ⊔ p ⊔ a)
interpret D X = Σ (Shape D) (λ s → Position D s → X)
levels : Container s p → Level → Level
levels {s} {p} D a = a ⊔ s ⊔ p
instance
  action : Action (levels C) (λ {a} → interpret C {a})
  action .act x = x
different : Container s p → {a : Level} → Set a → Set (s ⊔ p ⊔ a)
different D X = Σ (Shape D) (λ s → Position D s → Position D s → X)
law : Law (levels C) (λ {a} → |}
        ^ family ^ {| C {a})
law = record {}
|}
      in
      accepts ~bare:true ~options (source "interpret");
      rejects ~bare:true ~options (source "different")
        "No instance of type Action");
  it "should infer the sort of a predicate in a pointwise instance" (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source binders level =
        {|open import Agda.Primitive using (Level; Setω; _⊔_)
record Op {a b c} (A : Set a) (B : Set b) (C : Set c) : Setω where
  field _⇒_ : A → B → C
open Op ⦃ ... ⦄
private variable
  a b c x : Level
  T : Set a
instance
  base : Op (Set a) (Set b) (Set (a ⊔ b))
  base ._⇒_ A B = A → B
  point : {A : Set a} {B : Set b} {C : Set c} {X : Set x} ⦃ op : Op A B C ⦄ →
          Op (X → A) (X → B) (X → C)
  point ._⇒_ f g x = f x ⇒ g x
postulate
  P : {A : Set a} {B : Set b} → (A → B → Set c) → Set (a ⊔ b ⊔ c)
  test : |}
        ^ binders ^ {| → P |} ^ level ^ {| (R ⇒ S) → Set
|}
      in
      List.iter
        (fun binders ->
          accepts ~options ~bare:true (source binders "");
          rejects ~options ~bare:true
            (source binders "{c = Agda.Primitive.lsuc c}")
            "unsolved constraint")
        [
          "{A : Set a} {B : Set b} (R S : A → B → Set c)";
          "(R S : T → T → Set c)";
        ]);
  it "should let later composition premises determine an open join" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let law output =
        {|open import Agda.Primitive using (Level; _⊔_; Setω)
record Comp {a b c i j k} {A : Set a} {B : Set b} {C : Set c}
            (X : A → B → Set i) (Y : B → C → Set j) (Z : A → C → Set k) : Setω where
  no-eta-equality
record Assoc {a b c d i j k u v w} {A : Set a} {B : Set b} {C : Set c} {D : Set d}
             (X : A → B → Set i) (Y : B → C → Set j) (Z : C → D → Set k)
             (U : A → C → Set u) (V : B → D → Set v) (W : A → D → Set w)
             ⦃ xy : Comp X Y U ⦄ ⦃ yz : Comp Y Z V ⦄
             ⦃ xv : Comp X V W ⦄ ⦃ uz : Comp U Z W ⦄ : Setω where
private variable
  a b c d i j k : Level
instance
  comp : Comp {A = Set a} {B = Set b} {C = Set c}
    (λ A B → A → B → Set i) (λ B C → B → C → Set j)
    (λ A C → A → C → Set (i ⊔ b ⊔ j))
  comp = record {}
law : Assoc {A = Set a} {B = Set b} {C = Set c} {D = Set d}
  (λ A B → A → B → Set i) (λ B C → B → C → Set j) (λ C D → C → D → Set k) _ _ |}
        ^ output ^ {|
law = record {}
|}
      in
      accepts ~options ~bare:true (law "_");
      rejects ~options ~bare:true (law "(λ A D → A → D → Set i)") "No instance");
  it "should keep the level of a generalized type rigid during projection"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let prefix candidates =
        {|
open import Agda.Primitive using (Level; lsuc; lzero)
open import Agda.Builtin.Cubical.Path using (_≡_)
record Arrow (u : Level) : Set (lsuc u) where
  field Fn : Set u → Set u
open Arrow ⦃ ... ⦄ using (Fn)
private variable
  u : Level
  A : Set u
  P : A → Set u
  R : A → A → Set u
instance
|}
        ^ candidates
      in
      let source candidates =
        prefix candidates
        ^ {|
law : (f : Fn A) (x : A) → f x ≡ f x
law f x i = f x
|}
      in
      let general =
        "  arrow : ∀ {ℓ} → Arrow ℓ\n  arrow .Arrow.Fn X = X → X\n"
      in
      accepts ~bare:true ~options (source general);
      accepts ~bare:true ~options
        (prefix general
       ^ {|
law : (f : Fn A) (x : A) → P x → f x ≡ f x
law f x p i = f x
|});
      accepts ~bare:true ~options
        (prefix general
       ^ {|
law : (f : Fn A) (x : A) → R x x → f x ≡ f x
law f x p i = f x
|});
      rejects ~bare:true ~options
        (prefix general
       ^ {|
law : (f : Fn A) (x : A) → R (f x) (f x) → R (f x) (f x)
law f x p = p
|}
        )
        "not a function type";
      rejects ~bare:true ~options
        (prefix general
       ^ {|
law : (f : Fn A) (x : A) → P (f x) → P (f x)
law f x p = p
|})
        "not a function type";
      rejects ~bare:true ~options
        (source "  arrow : Arrow lzero\n  arrow .Arrow.Fn X = X → X\n")
        "No instance of type Arrow";
      rejects ~bare:true ~options
        (source
           (general ^ "  other : ∀ {ℓ} → Arrow ℓ\n  other .Arrow.Fn X = X\n"))
        "is not a function type")
