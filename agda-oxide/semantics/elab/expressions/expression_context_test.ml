let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should preserve the free suffix of a pair after a two-index split"
    (fun () ->
      let source =
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_)

data Cl : Bool → Set where
  cls : ∀ {z} → Bool → Cl z
data Pack (z : Bool) : Set where
  tagged : Cl z → Cl z → Pack z
data Expose {z : Bool} : Pack z → Set where
  tag : ∀ {x y} → Expose (tagged (cls x) (cls y))
data View {z : Bool} : Cl z → Cl z → Set where
  both : ∀ {x y} → View (cls x) (cls y)

data D : Bool → Set where
  proof : ∀ {b} → D b
data F : Bool → Set where
  proof : ∀ {b} → F b

case_of_ : {A B : Set} → A → (A → B) → B
case x of k = k x

keep : ∀ {A : Set} → A → A
keep y = y
val : (b : Bool) → D b
val b = proof

|}
      in
      let open_head clause =
        source
        ^ {|test : (z : Bool) → Σ Bool (λ _ → Σ (Cl z) (λ t → Σ (Cl z) (λ u → Σ Bool (λ _ → View t u)))) →
       Σ Bool (λ z → D z)
test z = λ (a , t , u , b , rest) → b , (case rest of λ where
  |}
        ^ clause ^ ")\n"
      in
      let fixed_head clause =
        source
        ^ {|test : (z : Bool) → Σ (Pack z) (λ a → Σ (Cl z) (λ t → Σ (Cl z) (λ u → Σ Bool (λ _ → Σ (Expose a) (λ _ → View t u))))) →
       Σ Bool (λ z → D z)
test z = λ (a , t , u , b , e , rest) → b , (case e of λ where
  tag → case rest of λ where
    |}
        ^ clause ^ ")\n"
      in
      List.iter
        (fun branch ->
          accepts ~bare:true (branch "both → keep proof");
          accepts ~bare:true (branch "both → keep (val b)");
          rejects ~bare:true (branch "(both {b}) → keep (val b)") "D b !=< D";
          rejects ~bare:true
            (branch "both → (λ x → val b) proof")
            "ambiguous constructor")
        [ open_head; fixed_head ];
      rejects ~bare:true (open_head "both → keep (val a)") "D (_ .fst) !=< D";
      rejects ~bare:true (fixed_head "both → keep (val true)") "D true !=< D");
  it "should infer the only record among overloaded constructor patterns"
    (fun () ->
      let source tail =
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Nat using (Nat)

data Other (A B : Set) : Set where
  _,_ : A → B → Other A B

data Third (A B : Set) : Set where
  empty : Third A B
  _,_ : A → B → Third A B

data Wrap (R : Bool → Bool → Set) (x y : Bool) : Set where
  inj : R x y → Wrap R x y

map : {R S : Bool → Bool → Set} {x y : Bool} →
      (∀ {i j} → R i j → S i j) → Wrap R x y → Wrap S x y
map f (inj r) = inj (f r)

R : Bool → Bool → Set
R x y = Σ Bool (λ _ → Nat)

Pack : Bool → Bool → Set
Pack x y = Σ Nat (λ _ → Bool)
|}
        ^ tail
      in
      let mapped relation pair =
        source
          (Printf.sprintf
             {|test : Wrap %s true false → Wrap Pack true false
test rel = let t = map (λ (a , b) → %s) rel in t
|}
             relation pair)
      in
      accepts ~bare:true (mapped "R" "b , a");
      rejects ~bare:true (mapped "R" "a , b") "Bool !=< Nat";
      rejects ~bare:true
        (mapped "(λ _ _ → Other Bool Nat)" "b , a")
        "Other Bool Nat";
      rejects ~bare:true
        (source
           {|record Alt (A B : Set) : Set where
  constructor _,_
  field
    first : A
    second : B

test : Bool
test = let t = map (λ (a , b) → b , a) in true
|})
        "a pattern binder needs the constructor of a record");
  it "should check a pair section against the selected dependent family"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source tag =
        {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Bool
open import Agda.Builtin.Unit using (⊤)

data Sum (A B : Set) : Set where
  left : A → Sum A B
  right : B → Sum A B

postulate
  Dec : Set → Set
  dmap : {P Q : Set} → (P → Q) → ((P → ⊤) → Q → ⊤) → Dec P → Dec Q
  [_,_] : {A B C : Set} → (A → C) → (B → C) → Sum A B → C
  _∘_ : {A : Set} {B : A → Set} {C : (a : A) → B a → Set} →
        ({a : A} (b : B a) → C a b) → (f : (a : A) → B a) → (a : A) → C a (f a)

test : (P : Bool → Set) → Dec (Sum (P false) (P true)) → Dec (Σ Bool P)
test P d = dmap ([ (false ,_) , (|}
        ^ tag
        ^ {| ,_) ]) (_∘ go) d
  where
  go : _
  go (false , x) = left x
  go (true , x) = right x
|}
      in
      accepts ~bare:true ~options (source "true");
      rejects ~bare:true ~options (source "false") "P true !=< P false");
  it "should check an indexed constructor section under congruence" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source head =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Vec {ℓ} (A : Set ℓ) : Nat → Set ℓ where
  [] : Vec A zero
  _∷_ : {n : Nat} → A → Vec A n → Vec A (suc n)
postulate
  cong : ∀ {ℓ ℓ'} {A : Set ℓ} {B : A → Set ℓ'} {x y : A} (f : (a : A) → B a) (p : x ≡ y) → PathP (λ i → B (p i)) (f x) (f y)
module _ {ℓ} (A : Set ℓ) (x y : A) where
  rep : (n : Nat) → A → Vec A n
  rep zero a = []
  rep (suc n) a = a ∷ rep n a
  use : (n : Nat) → rep n x ≡ rep n x
  use n = test n
    where
    test : (k : Nat) → rep k x ≡ rep k x
    test zero i = []
    test (suc k) = cong (|}
        ^ head ^ {| ∷_) (test k)
|}
      in
      accepts ~options ~bare:true (source "x");
      rejects ~options ~bare:true (source "y") "!=<");
  it "should compose with the path supplied by a dependent filler" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source endpoint =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical using (I; primINeg)
postulate
  _∙_ : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  cong : {A : Set} {B : A → Set} {x y : A} (f : (a : A) → B a) (p : x ≡ y) → PathP (λ i → B (p i)) (f x) (f y)
  fill : {A : Set} {x y z w : A} (p : x ≡ y) (q : y ≡ z) (r : z ≡ w)
         → PathP (λ i → p (primINeg i) ≡ r i) q ((p ∙ q) ∙ r)
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
test : {A : Set} {x y z : A} {a b c : y ≡ z} (p : x ≡ y)
       (q : a ≡ b) (r : b ≡ c) (i : I) →
       (p ∙ q (primINeg i)) ≡ (p ∙ |}
        ^ endpoint ^ {|)
test p q r i = cong (p ∙_) (fill q r refl i)
|}
      in
      accepts ~options ~bare:true (source "c");
      rejects ~options ~bare:true (source "b") "!=<");
  it "should keep the action on paths available until checking the operand"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source =
        {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Cubical.Path using (_≡_)
Apply : Bool → Set → Set → Set
Apply true A B = A → B
Apply false A B = B
record Act (m : Bool) (F A : Set) (B : F → Set) : Set₁ where
  no-eta-equality
  field act : (f : F) → Apply m A (B f)
open Act ⦃ ... ⦄ using (act)
instance
  point : {A B : Set} → Act true (A → B) A (λ _ → B)
  point .act f x = f x
  lift : {A B : Set} {x y : A} → Act true (A → B) (x ≡ y) (λ f → f x ≡ f y)
  lift .act f p i = f (p i)
|}
      in
      let both = source ^ "  {-# INCOHERENT lift #-}\n" in
      let action result =
        "test : {A B : Set} {x y : A} (f : A → B) (p : x ≡ y) → " ^ result
        ^ "\ntest f p = act f p\n"
      in
      accepts ~bare:true ~options (both ^ action "f x ≡ f y");
      let fields =
        both
        ^ {|
open import Agda.Builtin.Nat using (Nat; suc)
record Box : Set where field item : Nat
project : {x y : Box} → x ≡ y → Box.item x ≡ Box.item y
project p = act Box.item p
record Wide (a b c d e f g h i j k l m : Bool) : Set where field item : Nat
WideBox = Wide true true true true true true true true true true true true true
projectWide : {x y : WideBox} → x ≡ y → Wide.item x ≡ Wide.item y
projectWide p = act Wide.item p
raise : {x y : Nat} → x ≡ y → suc x ≡ suc y
raise p = act suc p
|}
      in
      accepts ~bare:true ~options fields;
      rejects ~bare:true ~options
        (fields
       ^ "bad : {x y : WideBox} → x ≡ y → Wide.item y ≡ Wide.item x\n\
          bad p = act Wide.item p\n")
        "No instance of type Act";
      rejects ~bare:true ~options
        (fields
       ^ "bad : {x y : Nat} → x ≡ y → suc y ≡ suc x\nbad p = act suc p\n")
        "No instance of type Act";
      accepts ~bare:true ~options
        (both
       ^ "test : {A B : Set} (f : A → B) (p : A) → B\ntest f p = act f p\n");
      rejects ~bare:true ~options
        (both ^ action "f y ≡ f x")
        "No instance of type Act";
      rejects ~bare:true ~options
        (source
       ^ {|
  second : {A B : Set} {x y : A} → Act true (A → B) (x ≡ y) (λ f → f x ≡ f y)
  second .act f p i = f (p i)
|}
       ^ action "f x ≡ f y")
        "Resolve instance argument");
  it "should infer a later field after comparing a singleton by eta" (fun () ->
      let source domain =
        {|
module test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
record R : Set where
  no-eta-equality
  constructor mk
  field
    u : |}
        ^ domain
        ^ {|
    n : Nat
postulate ap : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
test : ∀ {u v x y} → x ≡ y → mk u x ≡ mk v y
test {u} p = ap (mk u) p
|}
      in
      accepts ~bare:true (source "⊤");
      rejects ~bare:true (source "Nat") "!=<");
  it "should compare projected paths at the inferred singleton carrier"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let common =
        {|
open import Agda.Primitive using (Level)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; fst; snd; _,_)
open import Agda.Builtin.Bool using (Bool)
line : ∀ {ℓ} {T : Set ℓ} {x : T} → x ≡ x
line {x = x} i = x
postulate
  use : ∀ {ℓ} {A : Set ℓ} {B : Set} (g : B → A)
      → (b : B) (v : Σ A (λ _ → ⊤)) → (g b , tt) ≡ v
|}
      in
      accepts ~options ~bare:true
        (common
       ^ {|
test : (x y : ⊤) (b : ⊤) (v : Σ (x ≡ y) (λ _ → ⊤)) → v ≡ v
test x y = use (λ _ → line)
|}
        );
      let reject carrier =
        let source =
          Printf.sprintf
            {|
record E : Set where
  no-eta-equality
test : (x : %s) (b : ⊤) (v : Σ (x ≡ x) (λ _ → ⊤)) → v ≡ v
test x = use (λ _ → line)
|}
            carrier
        in
        rejects ~options ~bare:true (common ^ source) "!=<"
      in
      reject "Bool";
      reject "E");
  it "should expose a section in a result type before splitting a constructor"
    (fun () ->
      accepts ~bare:true ~options:"{-# OPTIONS --erased-cubical --erasure #-}\n"
        {|
Π[_] : {A : Set} → (A → Set) → Set
Π[_] {A} P = (a : A) → P a
data Acc {A : Set} (_<_ : A → A → Set) (x : A) : Set where
  acc : ((y : A) → y < x) → Acc _<_ x
module _ {A : Set} (_<_ : A → A → Set) (x : A) where
  test : Acc _<_ x → Π[ _< x ]
  test (acc r) = r
|});
  it "should learn branch domains before resolving actions in their bodies"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let common =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Bool using (Bool; true; false)
Arr : Bool → Set → Set → Set
Arr true A B = A → B
Arr false A B = (@0 _ : A) → B
record Like (m : Bool) (F A B : Set) : Set where
  infixl 80 _#_
  field _#_ : F → Arr m A B
open Like ⦃ ... ⦄
instance
  normal : {A B : Set} → Like true (A → B) A B
  normal ._#_ f = f
  erased : {A B : Set} → Like false (@0 A → B) A B
  erased ._#_ f = f
postulate
  choose : {A C : Set} → (A → C) → (A → C) → A → C
  f : Nat → Bool
infixr 1 _∘_
postulate _∘_ : ∀ {A B C : Set} → (B → C) → (A → B) → A → C
          id : Bool → Bool
[_,_] : ∀ {A C : Set} → (A → C) → (A → C) → A → C
[_,_] = choose
|}
      in
      let branch arg =
        common ^ "test : Bool\ntest = choose (λ x → f # x) (λ y → f # y) # "
        ^ arg ^ "\n"
      in
      let section input =
        common ^ "test : " ^ input
        ^ " → Bool\ntest = [ id ∘ f #_ , id ∘ f #_ ]\n"
      in
      let leading arg =
        common
        ^ {|
apply : (Nat → Nat) → Nat
apply f = f zero
test : (Nat → Nat) → Nat
test = ff where
  ff = [ _# |}
        ^ arg ^ " , apply ]\n"
      in
      accepts ~options ~bare:true (leading "zero");
      rejects ~options ~bare:true (leading "true") "No instance of type";
      accepts ~options ~bare:true (branch "zero");
      rejects ~options ~bare:true (branch "true") "Bool !=< Nat";
      accepts ~options ~bare:true (section "Nat");
      rejects ~options ~bare:true (section "Bool") "Bool !=< Nat");
  it "should check nested actions after learning the hidden index of a map"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source carrier =
        {|open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_)
Arr : Bool → Set → Set → Set
Arr true A B = A → B
Arr false A B = (@0 _ : A) → B
record Like (m : Bool) (F A B : Set) : Set where
  infixr 0 _#_
  field _#_ : F → Arr m A B
open Like ⦃ ... ⦄
instance
  normal : {A B : Set} → Like true (A → B) A B
  normal ._#_ f = f
second : {A : Set} {B C : A → Set} → ({x : A} → B x → C x) → Σ A B → Σ A C
second f (x , y) = x , f y
P : Set
P = Σ Bool (λ _ → Σ Nat (λ _ → Nat))
step : |}
        ^ carrier ^ " → " ^ carrier
        ^ {|
step n = n
test : P → P
test = second # second # step
|}
      in
      accepts ~options ~bare:true (source "Nat");
      rejects ~options ~bare:true (source "Bool") "!=<");
  it "should infer a leading section's action from a later function" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source arg =
        {|open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Bool using (Bool; true; false)
Arr : Bool → Set → Set → Set
Arr true A B = A → B
Arr false A B = (@0 _ : A) → B
record Like (m : Bool) (F A B : Set) : Set where
  field _#_ : F → Arr m A B
open Like ⦃ ... ⦄
instance
  normal : {A B : Set} → Like true (A → B) A B
  normal ._#_ f = f
  erased : {A B : Set} → Like false (@0 A → B) A B
  erased ._#_ f = f
record Effect : Set₁ where
  field M : Set → Set
record Idiom (E : Effect) : Set₁ where
  open Effect E
  field pure : {A : Set} → A → M A
        ap : {A B : Set} → M (A → B) → M A → M B
open Idiom ⦃ ... ⦄
module _ (E : Effect) ⦃ m : Idiom E ⦄ where
  open Effect E
  apply : M (Nat → Nat) → M Nat
  apply u = ap (pure (_# |}
        ^ arg ^ ")) u\n"
      in
      accepts ~options ~bare:true (source "zero");
      rejects ~options ~bare:true (source "true") "No instance of type");
  it "should wait for the binder before resolving a grouped numeral" (fun () ->
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let source body =
        {|open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Primitive using (Level)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.FromNat using (Number; fromNat)
open import Agda.Builtin.Unit using (⊤; tt)
instance
  nat : Number Nat
  nat = record { Constraint = λ _ → ⊤ ; fromNat = λ n → n }
F : {ℓ : Level} → Nat → Set ℓ → Set ℓ
F 0 A = A
F 1 A = A
F (suc (suc n)) A = (x y : A) → F (suc n) (x ≡ y)
test : (f : {A : Set} → (n : Nat) → F n A)
     → (g : {A : Set} {B : A → Set} (n : Nat) → ((x : A) → F n (B x)) → F n ((x : A) → B x))
     → (n a : Nat) → F (2 + suc n) (Nat → a ≡ a)
test f g n a = g (2 + suc n) λ x → |}
        ^ body ^ "\n"
      in
      List.iter
        (fun body -> accepts ~options ~bare:true (source body))
        [ "f (4 + n) _ _"; "(f (4 + n) _ _)"; "((f (4 + n) _ _))" ];
      rejects ~options ~bare:true (source "(f (5 + n) _ _)") "!=");
  it "should wait for the domain of a pointwise path before instance search"
    (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source ?(operand = "zero") evidence argument =
        {|open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Cubical.Path using (_≡_)
data Mode : Set where use skip : Mode
Run : Mode → Set
Run use = Nat → zero ≡ zero
Run skip = Nat
record Action (m : Mode) : Set where
  no-eta-equality
  field run : Nat → Run m
open Action ⦃ ... ⦄ using (run)
open Action ⦃ ... ⦄ using () renaming (run to _#_)
|}
        ^ evidence
        ^ {|map : {A : Set} → (A → zero ≡ zero) → A → zero ≡ zero
map h = h
outer : {A B : Set} → (A → B) → A → B
outer h = h
test : zero ≡ zero
test = outer (λ f → map |}
        ^ argument ^ ") zero " ^ operand ^ "\n"
      in
      let action =
        {|instance
  action : Action use
  action .Action.run n x _ = zero
|}
      in
      let duplicate =
        action ^ "  other : Action use\n  other .Action.run n x _ = zero\n"
      in
      List.iter
        (fun operand ->
          accepts ~bare:true ~options (source action operand);
          rejects ~bare:true ~options (source "" operand) "No instance of type";
          rejects ~bare:true ~options (source duplicate operand)
            "candidates action, other")
        [ "λ x → run f x"; "(f #_)" ];
      rejects ~bare:true ~options
        (source action "λ x → run f _")
        "unsolved metavariable";
      let box =
        {|record Box : Set where
  constructor box
  field
    ⦃ method ⦄ : Action use
    get : Nat
|}
      in
      rejects ~bare:true ~options
        (source ~operand:"(box zero)" (action ^ box) "λ x → run f (Box.get x)")
        "candidates x .method, action");
  it "should retain the hidden binder of a named proof over an empty domain"
    (fun () ->
      let source operand =
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Unit using (⊤; tt)
data Empty : Set where
Family : Empty → Set
Family ()
evidence : {x : Empty} → Family x
evidence {()}
consume : ({x : Empty} → Family x) → ⊤
consume _ = tt
test : ⊤
test = consume |}
        ^ operand ^ "\n"
      in
      accepts ~bare:true (source "evidence");
      accepts ~bare:true (source "((evidence))"));
  it "should require a known environment argument for an empty-domain proof"
    (fun () ->
      let source suffix application =
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Unit using (⊤; tt)
data Empty : Set where
data D : Set where
  a b : D
empty other : Empty → D
empty ()
other ()
Rel : D → D → Set
Rel a a = ⊤
Rel a b = ⊤
Rel b a = ⊤
Rel b b = ⊤
Evidence : (Empty → D) → (Empty → D) → Set
Evidence f g = {x : Empty} → Rel (f x) (g x)
evidence : Evidence empty empty
evidence {()}
consume : {f g : Empty → D} → Evidence f g → |}
        ^ suffix ^ "\ntest : ⊤\ntest = consume " ^ application ^ "\n"
      in
      let direct = source "⊤\nconsume _ = tt" in
      accepts ~bare:true (direct "{g = empty} evidence");
      accepts ~bare:true (direct "{g = empty} (evidence)");
      rejects ~bare:true (direct "evidence") "unsolved metavariable";
      rejects ~bare:true
        (direct "{f = other} {g = empty} evidence")
        "empty x0 !=< other x0";
      rejects ~bare:true
        (source "D → ⊤\nconsume _ _ = tt" "evidence a")
        "unsolved metavariable");
  it "should finish an empty hidden argument after later indices are known"
    (fun () ->
      let source index =
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Unit using (⊤; tt)
data Context : Set where
  nil ext : Context
data Var : Context → Set where
  vz : Var ext
data D : Set where
  a b : D
Env : Context → Set
Env c = Var c → D
empty : Env nil
empty ()
Rel : D → D → Set
Rel a a = ⊤
Rel a b = ⊤
Rel b a = ⊤
Rel b b = ⊤
Evidence : {c : Context} → Env c → Env c → Set
Evidence {c} f g = {x : Var c} → Rel (f x) (g x)
evidence : Evidence empty empty
evidence {()}
data Trace {c : Context} (f g : Env c) : Set where
  done : Trace f g
fixed : Trace empty empty
fixed = done
consume : {c : Context} {f g : Env c} → Evidence f g → Trace f g → ⊤
consume _ _ = tt
test : ⊤
test with consume (evidence) |}
        ^ index ^ "\n... | tt = tt\n"
      in
      accepts ~bare:true (source "fixed");
      rejects ~bare:true (source "done") "unsolved metavariable");
  it "should recheck a local relation computed by the pending type family"
    (fun () ->
      let source relation depth application =
        Printf.sprintf
          {|
import Agda.Builtin.Sigma as S
G : ℕ → Set → Set₁
G zero A = %s
G (suc n) A = S.Σ (G zero A) (λ E → (x y : A) → G %s (%s))
|}
          relation depth application
      in
      let binary = "A → A → Set" in
      accepts (source binary "n" "E x y");
      accepts (source binary "n" "E y y");
      rejects (source binary "_" "E x y") "unsolved metavariable";
      List.iter
        (fun relation -> rejects (source relation "n" "E x y") "!=<")
        [ "A → ℕ → Set"; "Set"; "{x : A} → A → Set" ];
      rejects (source binary "(suc n)" "E x y") "termination checking failed");
  it "should compare constructor arguments at the domain of a local family"
    (fun () ->
      let source ?(directive = "") target =
        Printf.sprintf
          {|
record Unit : Set where
  %s
  constructor star
data Sum : Set where
  left right : Unit → Sum
test : (A B : Sum → Set) (i : Unit) → A (right i) → (j : Unit) → %s
test A B i x j = x
|}
          directive target
      in
      accepts ~bare:true (source "A (right j)");
      rejects ~bare:true
        (source ~directive:"no-eta-equality" "A (right j)")
        "!=<";
      rejects ~bare:true (source "A (left j)") "!=<";
      rejects ~bare:true (source "B (right j)") "!=<")
