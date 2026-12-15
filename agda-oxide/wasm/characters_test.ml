let check compare =
  Test.describe "Unicode tables" @@ fun it ->
  it "should map a supplementary character and leave punctuation unchanged"
    (fun () ->
      compare ~expected:[ "cases" ]
        {|open import Agda.Builtin.Char using (Char; primToLower; primToUpper)

cases : List Char
cases = primToLower '𐐀' ∷ primToUpper '𐐨' ∷ primToUpper '.' ∷ []
|})
