let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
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
  it "should distinguish the first name words of constructors of one datatype"
    (fun () ->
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

data Flag : Set where
  on off : Flag
data State : Set where
  ready : State

module Choose where
  data Local : Set where
    left right : Local
module Alias = Choose

|}
      in
      accepts ~bare:true
        (header
       ^ {|
a : (first (quote on) == first (quote off)) ≡ false
a = refl
b : (first (quote off) == first (quote on)) ≡ false
b = refl
c : (first (quote on) == first (quote on)) ≡ true
c = refl
|}
        );
      let reject goal =
        rejects ~bare:true
          (header ^ "wrong : " ^ goal ^ "\nwrong = refl\n")
          "!="
      in
      reject "(first (quote on) == first (quote off)) ≡ true";
      reject "(second (quote on) == second (quote off)) ≡ false";
      reject "first (quote on) ≡ 0";
      reject "(first (quote on) == first (quote ready)) ≡ true";
      reject "(first (quote Alias.left) == first (quote Alias.right)) ≡ true";
      (* The first word alone cannot distinguish arbitrary globals or copies. *)
      reject "(first (quote on) == first (quote ready)) ≡ false";
      reject "(first (quote Alias.left) == first (quote Alias.right)) ≡ false");
  it "should reduce a diagonal name-word proof only through reflexivity"
    (fun () ->
      let source step =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Word using (Word64; primWord64ToNat)
open import Agda.Builtin.Word.Properties using (primWord64ToNatInjective)
open import Agda.Builtin.Reflection using (primQNameToWord64s)
open import Agda.Builtin.Sigma using (fst)

data Empty : Set where
T : Bool → Set
T true = ⊤
T false = Empty

map : ∀ {a} {A : Set a} {b} {B : Set b} (f : A → B) {x y} → x ≡ y → f x ≡ f y
map f refl = %s

same : ∀ m n → T (m == n) → m ≡ n
same zero zero _ = refl
same (suc m) (suc n) p = map suc (same m n p)

w : Word64
w = fst (primQNameToWord64s (quote Nat))

lemma : w ≡ w
lemma = primWord64ToNatInjective w w (same (primWord64ToNat w) (primWord64ToNat w) tt)

law : lemma ≡ refl
law = refl
|}
          step
      in
      accepts ~bare:true (source "refl");
      rejects ~bare:true (source "stopped where postulate stopped : _") "!=<")
