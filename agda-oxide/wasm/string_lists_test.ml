let check compare =
  Test.describe "String lists" @@ fun it ->
  it "should take strings of one, two and no units apart and rebuild them"
    (fun () ->
      compare
        ~expected:[ "heads"; "rebuilt"; "empty" ]
        {|open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.String using (String; primStringFromList; primStringToList; primStringUncons)

heads : List (Maybe (Σ Char (λ _ → String)))
heads = primStringUncons "a𝔸" ∷ primStringUncons "𝔸a" ∷ primStringUncons "" ∷ []

rebuilt : String
rebuilt = primStringFromList (primStringToList "𝔸b𝔹")

empty : String
empty = primStringFromList (primStringToList "")
|})
