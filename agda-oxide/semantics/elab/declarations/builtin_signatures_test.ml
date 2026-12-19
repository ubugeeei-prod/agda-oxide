let accepts, rejects = Source_cases.(accepts, rejects)
let nat = Pragmas_builtin_sources_test.nat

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
        ]);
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
  it "should compare matching word projections only on quoted names" (fun () ->
      let header =
        {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Word
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
first second : Name → Nat
first x = primWord64ToNat (fst (primQNameToWord64s x))
second x = primWord64ToNat (snd (primQNameToWord64s x))
|}
      in
      accepts ~bare:true
        (header
       ^ {|
a : (first (quote Nat) == first (quote Nat)) ≡ true
a = refl
b : (second (quote zero) == second (quote zero)) ≡ true
b = refl
|}
        );
      let wrong goal = rejects ~bare:true (header ^ goal ^ "\n") "!=" in
      wrong "a : (first (quote Nat) == first (quote Nat)) ≡ false\na = refl";
      wrong "a : (first (quote Nat) == second (quote Nat)) ≡ true\na = refl";
      wrong "v : ∀ x → (first x == first x) ≡ true\nv x = refl");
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
         {-# BUILTIN EQUALITY E #-}\n")
