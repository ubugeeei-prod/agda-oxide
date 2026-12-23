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
      rejects ~bare:true ~options (source overlap "box x") "!=< A")
