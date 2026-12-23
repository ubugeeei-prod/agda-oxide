let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it
    "should specialize a checked equivalence projection and verify its full \
     fiber" (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let imports =
        {|
open import Agda.Primitive using (Level; _⊔_)
open import Agda.Primitive.Cubical using (I; Partial; PartialP)
open import Agda.Builtin.Cubical.Sub using (Sub)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ; fst; snd)
postulate P : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → Set (a ⊔ b)
|}
      in
      let relation =
        {|
E : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
E A B = Σ (A → B) P
{-# BUILTIN EQUIV E #-}
|}
      in
      let proof fn path =
        Printf.sprintf
          {|
forward : ∀ {a b} {A : Set a} {B : Set b} → E A B → A → B
forward w = fst w
{-# BUILTIN EQUIVFUN %s #-}
F : ∀ {a b} {A : Set a} {B : Set b} → E A B → B → Set (a ⊔ b)
F {A = A} w y = Σ A (λ x → %s)
postulate
  raw : ∀ {a b} (A : Set a) (B : Set b) (w : E A B)
    (y : B) (i : I) (p : Partial i (F w y)) → Sub (F w y) i p
extend : ∀ {a b} (A : Set a) (B : Set b) (w : E A B)
  (y : B) (i : I) (p : Partial i (F w y)) → Sub (F w y) i p
extend = raw
{-# BUILTIN EQUIVPROOF extend #-}
|}
          fn path
      in
      let accept body = accepts ~options ~bare:true (imports ^ body) in
      let reject body = rejects ~options ~bare:true (imports ^ body) in
      let path = "fst w x ≡ y" in
      accept (relation ^ proof "fst" path);
      accept (relation ^ proof "forward" path);
      reject
        (relation ^ proof "fst" path
       ^ {|
primitive
  primGlue : ∀ {a b} (A : Set a) {i : I} (T : Partial i (Set b))
    (e : PartialP i (λ o → E (T o) A)) → Set b
|}
        )
        "primGlue needs a checked equivalence with contractible fibers";
      reject (relation ^ proof "snd" path) "EQUIVFUN does not have the type";
      reject
        {|
T : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
T A B = A → B
{-# BUILTIN EQUIV T #-}
{-# BUILTIN EQUIVFUN fst #-}
|}
        "EQUIVFUN does not have the type";
      reject
        {|
E : (a b : Level) → Set a → Set b → Set (a ⊔ b)
E a b A B = Σ (A → B) P
{-# BUILTIN EQUIV E #-}
|}
        "EQUIV does not have the type";
      reject
        {|
module M {a b : Level} where
  E : Set a → Set b → Set (a ⊔ b)
  E A B = Σ (A → B) P
  {-# BUILTIN EQUIV E #-}
|}
        "cannot appear inside a bound context";
      reject
        (relation ^ proof "fst" "y ≡ fst w x")
        "EQUIVPROOF does not have the type";
      reject
        (relation ^ proof "fst" "fst w x ≡ fst w x")
        "EQUIVPROOF does not have the type";
      reject
        (relation ^ "import Agda.Builtin.Cubical.Equiv\n")
        "duplicate binding for builtin EQUIV");
  it "should check all three Glue telescopes and use the selected forward map"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source binder rel level output input =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical using (I; i1; Partial; PartialP)
open import Agda.Builtin.Cubical.Equiv using (_≃_)
primitive
  primGlue : ∀ {a b} %s {i : I} (T : Partial i (Set b))
    (e : PartialP i (λ o → %s)) → %s
  prim^glue : ∀ {a b} {A : Set a} {i : I} {T : Partial i (Set b)}
    {e : PartialP i (λ o → T o ≃ A)} → PartialP i T → A → %s
  prim^unglue : ∀ {a b} {A : Set a} {i : I} {T : Partial i (Set b)}
    {e : PartialP i (λ o → T o ≃ A)} → %s → A
|}
          binder rel level output input
      in
      let explicit = source "(A : Set a)" and rel = "T o ≃ A" in
      let set = "Set b" and result = "primGlue A T e" in
      let good = explicit rel set result result in
      accepts ~options ~bare:true
        (good
       ^ {|
open import Agda.Builtin.Sigma using (fst)
open import Agda.Builtin.Cubical.Path using (_≡_)
total : ∀ {a b} {A : Set a} {B : Set b} (e : B ≃ A) (z : B) → A
total {A = A} {B} e z = prim^unglue {A = A} {i = i1} {T = λ _ → B} {e = λ _ → e} z
total-β : ∀ {a b} {A : Set a} {B : Set b} (e : B ≃ A) (z : B) → total e z ≡ fst e z
total-β e z _ = fst e z
|}
        );
      let reject body = rejects ~options ~bare:true body in
      reject
        (good
       ^ {|
bad : ∀ {a b} {A : Set a} {B : Set b} (e : B ≃ A) (x : B) (y : A) → B
bad {A = A} {B} e x y = prim^glue {A = A} {i = i1} {T = λ _ → B} {e = λ _ → e} (λ _ → x) y
|}
        )
        "on the glue face";
      let embedded = "import Agda.Builtin.Cubical.Glue\n" in
      reject (embedded ^ good) "duplicate binding for primitive primGlue";
      reject (good ^ embedded) "duplicate binding for builtin primGlue";
      List.iter
        (fun body -> reject body "does not have the type of the primitive")
        [
          source "{A : Set a}" rel set result result;
          explicit "A ≃ T o" set result result;
          explicit rel "Set a" result result;
          explicit rel set "A" result;
          explicit rel set result "A";
        ]);
  it "should verify the selected center and the extension at the empty face"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source extension =
        Printf.sprintf
          {|
open import Agda.Primitive using (_⊔_)
open import Agda.Primitive.Cubical using (I; i0; i1; itIsOne; Partial; PartialP; primHComp)
open import Agda.Builtin.Cubical.Sub using (Sub; inS)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ; fst; snd)
record Con {a} (A : Set a) : Set a where
  field
    c : A
    p : (x : A) → c ≡ x
F : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → B → Set (a ⊔ b)
F {A = A} f y = Σ A (λ x → f x ≡ y)
record Proof {a b} {A : Set a} {B : Set b} (f : A → B) : Set (a ⊔ b) where
  field
    contract : (y : B) → Con (F f y)
E : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
E A B = Σ (A → B) Proof
{-# BUILTIN EQUIV E #-}
{-# BUILTIN EQUIVFUN fst #-}
%s
{-# BUILTIN EQUIVPROOF extend #-}
primitive
  primGlue : ∀ {a b} (A : Set a) {i : I} (T : Partial i (Set b))
    (e : PartialP i (λ o → E (T o) A)) → Set b
|}
          extension
      in
      accepts ~options ~bare:true
        (source
           {|
extend : ∀ {a b} (A : Set a) (B : Set b) (w : E A B)
  (y : B) (i : I) (p : Partial i (F (fst w) y)) → Sub (F (fst w) y) i p
extend A B w y i u = inS (primHComp
  (λ j → λ { (i = i1) → Con.p k (u itIsOne) j ; (i = i0) → Con.c k }) (Con.c k))
  where
    k = Proof.contract (snd w) y
|});
      rejects ~options ~bare:true
        (source
           {|
postulate
  raw : ∀ {a b} (A : Set a) (B : Set b) (w : E A B)
    (y : B) (i : I) (p : Partial i (F (fst w) y)) → Sub (F (fst w) y) i p
extend : ∀ {a b} (A : Set a) (B : Set b) (w : E A B)
  (y : B) (i : I) (p : Partial i (F (fst w) y)) → Sub (F (fst w) y) i p
extend = raw
|})
        "primGlue needs a checked equivalence with contractible fibers");
  it "should check declared universe primitives against the imported operations"
    (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source binder lid output face =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level)
open import Agda.Primitive.Cubical using (I; i0; i1; Partial; PartialP; primHComp)
open import Agda.Builtin.Cubical.Sub using (Sub; primSubOut)
primitive
  prim^glueU : %s {i : I} {T : I → Partial i (Set l)}
    {A : Sub (Set l) i (T i0)} →
    PartialP i (T %s) → primSubOut A → primHComp T (primSubOut A)
  prim^unglueU : {l : Level} {i : I} {T : I → Partial i (Set l)}
    {A : Sub (Set l) i (T i0)} →
    %s → primSubOut A
  primFaceForall : %s
|}
          binder lid output face
      in
      let output = "primHComp T (primSubOut A)" and face = "(I → I) → I" in
      let hidden = source "{l : Level}" in
      let good = hidden "i1" output face in
      accepts ~options ~bare:true good;
      rejects ~options ~bare:true
        ("import Agda.Builtin.Cubical.HCompU\n" ^ good)
        "duplicate binding for primitive prim^glueU";
      rejects ~options ~bare:true
        (good ^ "import Agda.Builtin.Cubical.HCompU\n")
        "duplicate binding for builtin prim^glueU";
      List.iter
        (fun body ->
          rejects ~options ~bare:true body
            "does not have the type of the primitive")
        [
          source "(l : Level)" "i1" output face;
          hidden "i0" output face;
          hidden "i1" "primSubOut A" face;
          hidden "i1" output "I → I";
        ]);
  it
    "should check the transported point and its fiber before enabling transport"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source binder result =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level; SSetω)
open import Agda.Primitive.Cubical using (I; i0; i1; Partial; primTransp)
open import Agda.Builtin.Cubical.Sub using (Sub; primSubOut)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ)
Witness : SSetω
Witness = %s (E : I → Set l) (i : I)
  (a : Partial i (E i0))
  (b : Sub (E i1) i (λ o → primTransp E i0 (a o))) → %s
postulate raw : Witness
witness : Witness
witness = raw
{-# BUILTIN TRANSPPROOF witness #-}
|}
          binder result
      in
      let fiber rhs = "Σ (E i0) (λ x → primTransp E i0 x ≡ " ^ rhs ^ ")" in
      let result = fiber "primSubOut b" in
      let hidden = source "{l : Level}" in
      accepts ~options ~bare:true (hidden result);
      rejects ~options ~bare:true
        (hidden result ^ "{-# BUILTIN TRANSPPROOF witness #-}\n")
        "duplicate binding for builtin TRANSPPROOF";
      List.iter
        (fun body ->
          rejects ~options ~bare:true body "TRANSPPROOF does not have the type")
        [
          source "(l : Level)" result;
          hidden (fiber "primTransp E i0 x");
          hidden "E i0";
        ])
