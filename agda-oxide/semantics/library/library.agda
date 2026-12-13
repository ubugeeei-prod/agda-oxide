{-# OPTIONS --safe --without-K #-}

module library where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_; _*_; _==_)
  renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Char using
  (Char; primCharToNat; primNatToChar; primCharEquality; primIsLower; primIsDigit;
   primIsAlpha; primIsSpace; primIsAscii; primIsLatin1; primIsPrint; primIsHexDigit;
   primToUpper; primToLower)
open import Agda.Builtin.String using
  (String; primStringAppend; primStringEquality; primShowNat; primShowChar;
   primShowString; primStringToList; primStringFromList; primStringUncons)
open import Agda.Builtin.Int using (Int; pos; negsuc; primShowInteger)

-- The kernel evaluates these builtins directly on literals. The clauses in
-- the embedded modules remain the definition; these laws are consequences the
-- literal fast paths must agree with.
+-∸-cancel : ∀ n m → (n + m) - n ≡ m
+-∸-cancel zero m = refl
+-∸-cancel (suc n) m = +-∸-cancel n m

∸-self : ∀ n → n - n ≡ 0
∸-self zero = refl
∸-self (suc n) = ∸-self n

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

*-zeroˡ : ∀ n → 0 * n ≡ 0
*-zeroˡ n = refl

literal-arithmetic : (2 + 3) * 4 - 5 ≡ 15
literal-arithmetic = refl

escaped-character : '猫' ≡ '\x732b'
escaped-character = refl

escaped-string : "猫😀" ≡ "\x732b\x1f600"
escaped-string = refl

string-gap : "ab\
             \cd" ≡ "abcd"
string-gap = refl

surrogate-string : "\xd800" ≡ "\xfffd"
surrogate-string = refl

surrogate-character : primNatToChar 55296 ≡ '\xfffd'
surrogate-character = refl

wrap-character : primNatToChar 1114177 ≡ 'A'
wrap-character = refl

character-code : primCharToNat '猫' ≡ 29483
character-code = refl

different-characters : primCharEquality 'A' 'a' ≡ false
different-characters = refl

unicode-upper : primToUpper 'σ' ≡ 'Σ'
unicode-upper = refl

unicode-lower : primToLower 'Σ' ≡ 'σ'
unicode-lower = refl

unicode-is-lower : primIsLower 'σ' ≡ true
unicode-is-lower = refl

unicode-letter : primIsAlpha '猫' ≡ true
unicode-letter = refl

ascii-digit : primIsDigit '\x0660' ≡ false
ascii-digit = refl

unicode-space : primIsSpace '\xa0' ≡ true
unicode-space = refl

unicode-line-separator : primIsSpace '\x2028' ≡ false
unicode-line-separator = refl

ascii-bound : primIsAscii '\x80' ≡ false
ascii-bound = refl

latin1-bound : primIsLatin1 '\xff' ≡ true
latin1-bound = refl

unicode-printable : primIsPrint '😀' ≡ true
unicode-printable = refl

ascii-hex-digit : primIsHexDigit 'F' ≡ true
ascii-hex-digit = refl

show-unicode-character : primShowChar '猫' ≡ "'猫'"
show-unicode-character = refl

show-newline-character : primShowChar '\n' ≡ "'\\n'"
show-newline-character = refl

show-apostrophe-character : primShowChar '\'' ≡ "'''"
show-apostrophe-character = refl

show-empty-string : primShowString "" ≡ "\"\""
show-empty-string = refl

show-printable-string : primShowString "猫😀" ≡ "\"猫😀\""
show-printable-string = refl

show-escaped-string : primShowString "\\\"\DEL\n" ≡ "\"\\\\\\\"\\DEL\\n\""
show-escaped-string = refl

show-decimal-escape : primShowString "\x2028\&1" ≡ "\"\\8232\\&1\""
show-decimal-escape = refl

show-control-escape : primShowString "\SO\&H" ≡ "\"\\SO\\&H\""
show-control-escape = refl

empty-string-to-list : primStringToList "" ≡ []
empty-string-to-list = refl

string-to-unicode-list : primStringToList "aΣ猫😀\n" ≡ 'a' ∷ 'Σ' ∷ '猫' ∷ '😀' ∷ '\n' ∷ []
string-to-unicode-list = refl

empty-string-from-list : primStringFromList [] ≡ ""
empty-string-from-list = refl

string-from-unicode-list : primStringFromList ('😀' ∷ '猫' ∷ 'Σ' ∷ '\0' ∷ []) ≡ "😀猫Σ\0"
string-from-unicode-list = refl

string-list-roundtrip : primStringFromList (primStringToList "猫😀") ≡ "猫😀"
string-list-roundtrip = refl

uncons-empty-string : primStringUncons "" ≡ nothing
uncons-empty-string = refl

uncons-single-character : primStringUncons "Σ" ≡ just ('Σ' , "")
uncons-single-character = refl

uncons-supplementary-character : primStringUncons "😀猫" ≡ just ('😀' , "猫")
uncons-supplementary-character = refl

suffix : String → String
suffix value with primStringUncons value
... | nothing = ""
... | just (_ , rest) = rest

shared-suffix : suffix "a猫abcdef" ≡ "猫abcdef"
shared-suffix = refl

append-suffix : primStringAppend (suffix "a猫abc") (suffix "b😀def") ≡ "猫abc😀def"
append-suffix = refl

compare-suffix : primStringEquality (suffix "a猫abcdef") (suffix "b猫abcdef") ≡ true
compare-suffix = refl

display-suffix : primShowString (suffix "a猫abcdef\n") ≡ "\"猫abcdef\\n\""
display-suffix = refl

list-from-suffix : primStringToList (suffix "a猫ab") ≡ '猫' ∷ 'a' ∷ 'b' ∷ []
list-from-suffix = refl

append-number : primStringAppend "猫" (primShowNat 42) ≡ "猫42"
append-number = refl

same-string : primStringEquality "😀" "\x1f600" ≡ true
same-string = refl

show-integer-zero : primShowInteger (pos 0) ≡ "0"
show-integer-zero = refl

show-integer-negative : primShowInteger (negsuc 41) ≡ "-42"
show-integer-negative = refl

show-integer-limit : primShowInteger (negsuc 4611686018427387903) ≡ "-4611686018427387904"
show-integer-limit = refl

-- Denotational equality, numeric comparison and conversion are separate
-- operations. These equations exercise the results of the pinned evaluator.
module Binary64 where
  open import Agda.Builtin.Float using
    (primFloatEquality; primFloatInequality; primFloatLess;
     primFloatIsNaN; primFloatIsInfinite; primFloatIsNegativeZero;
     primFloatIsSafeInteger; primFloatToWord64; primNatToFloat; primIntToFloat;
     primFloatPlus; primFloatMinus; primFloatTimes; primFloatDiv;
     primFloatNegate; primFloatSqrt; primFloatRound; primFloatFloor;
     primFloatCeiling; primFloatDecode; primFloatEncode; primFloatToRatio)
  open import Agda.Builtin.Word using (primWord64FromNat)

  positiveZero : primFloatEquality 0.0 -0.0 ≡ true
  positiveZero = refl
  negativeZero : primFloatIsNegativeZero (primFloatNegate 0.0) ≡ true
  negativeZero = refl
  negativeBits : primFloatToWord64 -0.0 ≡ just (primWord64FromNat 9223372036854775808)
  negativeBits = refl
  nanBits : primFloatToWord64 (primFloatDiv 0.0 0.0) ≡ nothing
  nanBits = refl
  nanSelf : primFloatEquality (primFloatDiv 0.0 0.0) (primFloatDiv 0.0 0.0) ≡ false
  nanSelf = refl
  nanRefl : primFloatDiv 0.0 0.0 ≡ primFloatSqrt -1.0
  nanRefl = refl
  infinite : primFloatIsInfinite (primFloatDiv 1.0 0.0) ≡ true
  infinite = refl
  finite : primFloatIsNaN (primFloatMinus 0.5 1.0) ≡ false
  finite = refl
  lessOrEqual : primFloatInequality 6e0 6.0 ≡ true
  lessOrEqual = refl
  ordered : primFloatLess -0.0 0.0 ≡ false
  ordered = refl
  fraction : primFloatIsSafeInteger (primFloatPlus 1.0 0.5) ≡ false
  fraction = refl
  product : primFloatTimes 2.5 -2.0 ≡ -5.0
  product = refl
  tie : primFloatRound -2.5 ≡ just (negsuc 1)
  tie = refl
  odd : primFloatRound -3.5 ≡ just (negsuc 3)
  odd = refl
  lower : primFloatFloor -0.5 ≡ just (negsuc 0)
  lower = refl
  upper : primFloatCeiling 0.5 ≡ just (pos 1)
  upper = refl
  big : primFloatFloor 18446744073709551616.0 ≡ just (pos 18446744073709551616)
  big = refl
  toFloat : primNatToFloat 18446744073709551616 ≡ 18446744073709551616.0
  toFloat = refl
  fromNegative : primIntToFloat (negsuc 9007199254740993) ≡ -9007199254740994.0
  fromNegative = refl
  decoded : primFloatDecode -6.0 ≡ just (negsuc 2 , pos 1)
  decoded = refl
  encoded : primFloatEncode (negsuc 2) (negsuc 0) ≡ just -1.5
  encoded = refl
  largeExponent : primFloatEncode (pos 1) (pos 972) ≡ nothing
  largeExponent = refl
  ratio : primFloatToRatio -0.375 ≡ (negsuc 2 , pos 8)
  ratio = refl
  nonfinite : primFloatDecode (primFloatDiv 1.0 0.0) ≡ nothing
  nonfinite = refl

-- The original lookup remains available when indexed placement exhausts its
-- budget. With an index for the same bindings, either choice gives one answer.
resolve : {Name Source : Set} →
  (Name → Maybe Source) → (Name → Maybe Source) → Bool → Name → Maybe Source
resolve original indexed false name = original name
resolve original indexed true name = indexed name

resolve-same : ∀ {Name Source : Set} (original indexed : Name → Maybe Source)
  available name → indexed name ≡ original name →
  resolve original indexed available name ≡ original name
resolve-same original indexed false name agrees = refl
resolve-same original indexed true name agrees = agrees
