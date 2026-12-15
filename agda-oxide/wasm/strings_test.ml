let check compare =
  Test.describe "String runtime" @@ fun it ->
  it "should preserve adjacent surrogate pairs across concatenation" (fun () ->
      compare ~expected:[ "letters" ]
        {|open import Agda.Builtin.String using (String; primStringAppend; primStringToList)
open import Agda.Builtin.Char using (Char)

letters : List Char
letters = primStringToList (primStringAppend "x𝔸" "𝔹y")
|})
