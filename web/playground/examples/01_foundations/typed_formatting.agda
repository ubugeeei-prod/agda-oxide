{-# OPTIONS --safe #-}
module typed_formatting where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String; primShowNat; primStringAppend; primStringFromList; primStringToList)

-- A format is a sequence of text and argument slots. The parser accepts
-- %n for a natural, %b for a Boolean, and %% for a literal percent sign.
data Format : Set where
  done : Format
  text : String → Format → Format
  number boolean : Format → Format

prepend : (Format → Format) → Maybe Format → Maybe Format
prepend part nothing = nothing
prepend part (just rest) = just (part rest)

parse : List Char → Maybe Format
parse [] = just done
parse ('%' ∷ []) = nothing
parse ('%' ∷ 'n' ∷ rest) = prepend number (parse rest)
parse ('%' ∷ 'b' ∷ rest) = prepend boolean (parse rest)
parse ('%' ∷ '%' ∷ rest) = prepend (text "%") (parse rest)
parse ('%' ∷ _ ∷ _) = nothing
parse (c ∷ rest) = prepend (text (primStringFromList (c ∷ []))) (parse rest)

-- A text part consumes no argument. Each slot adds an arrow of its own type.
Renderer : Format → Set
Renderer done = String
Renderer (text _ rest) = Renderer rest
Renderer (number rest) = Nat → Renderer rest
Renderer (boolean rest) = Bool → Renderer rest

showBool : Bool → String
showBool false = "false"
showBool true = "true"

formatFrom : (spec : Format) → String → Renderer spec
formatFrom done prefix = prefix
formatFrom (text literal rest) prefix =
  formatFrom rest (primStringAppend prefix literal)
formatFrom (number rest) prefix =
  λ n → formatFrom rest (primStringAppend prefix (primShowNat n))
formatFrom (boolean rest) prefix =
  λ b → formatFrom rest (primStringAppend prefix (showBool b))

data InvalidFormat : Set where
  invalid-format : InvalidFormat

ParsedRenderer : Maybe Format → Set
ParsedRenderer nothing = InvalidFormat
ParsedRenderer (just spec) = Renderer spec

format : (parsed : Maybe Format) → ParsedRenderer parsed
format nothing = invalid-format
format (just spec) = formatFrom spec ""

printf : (source : String) → ParsedRenderer (parse (primStringToList source))
printf source = format (parse (primStringToList source))

-- An explicit list of arguments is indexed by the same format. Applying
-- a renderer to those arguments agrees with collecting and joining chunks.
data Values : Format → Set where
  empty : Values done
  literal-value : {literal : String} {rest : Format} →
    Values rest → Values (text literal rest)
  number-value : {rest : Format} → Nat → Values rest → Values (number rest)
  boolean-value : {rest : Format} → Bool → Values rest → Values (boolean rest)

apply : (spec : Format) → Renderer spec → Values spec → String
apply done rendered empty = rendered
apply (text _ rest) rendered (literal-value vs) = apply rest rendered vs
apply (number rest) rendered (number-value n vs) = apply rest (rendered n) vs
apply (boolean rest) rendered (boolean-value b vs) = apply rest (rendered b) vs

chunks : (spec : Format) → Values spec → List String
chunks done empty = []
chunks (text literal rest) (literal-value vs) = literal ∷ chunks rest vs
chunks (number rest) (number-value n vs) = primShowNat n ∷ chunks rest vs
chunks (boolean rest) (boolean-value b vs) = showBool b ∷ chunks rest vs

join : String → List String → String
join prefix [] = prefix
join prefix (part ∷ rest) = join (primStringAppend prefix part) rest

format-correct : (spec : Format) (prefix : String) (values : Values spec) →
  apply spec (formatFrom spec prefix) values ≡ join prefix (chunks spec values)
format-correct done prefix empty = refl
format-correct (text literal rest) prefix (literal-value vs) =
  format-correct rest (primStringAppend prefix literal) vs
format-correct (number rest) prefix (number-value n vs) =
  format-correct rest (primStringAppend prefix (primShowNat n)) vs
format-correct (boolean rest) prefix (boolean-value b vs) =
  format-correct rest (primStringAppend prefix (showBool b)) vs

-- A checked format string can be used exactly like an ordinary function.
retry-status : Nat → Bool → String
retry-status = printf "retry %n: %b"

first-retry-message : String
first-retry-message = retry-status 1 false

first-retry : first-retry-message ≡ "retry 1: false"
first-retry = refl

last-retry : retry-status 42 true ≡ "retry 42: true"
last-retry = refl

escaped-percent : printf "%n%% ready" 100 ≡ "100% ready"
escaped-percent = refl

without-slots : printf "ready" ≡ "ready"
without-slots = refl

unknown-slot : printf "%q" ≡ invalid-format
unknown-slot = refl

unfinished-slot : printf "done %" ≡ invalid-format
unfinished-slot = refl
