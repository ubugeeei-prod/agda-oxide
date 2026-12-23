let check compare =
  Test.describe "Surrogate pairs" @@ fun it ->
  it "should split and combine the first and last supplementary code points"
    (fun () ->
      compare
        ~expected:[ "ends"; "rebuilt"; "shown" ]
        {|open import Agda.Builtin.String using (String; primShowString; primStringFromList; primStringToList)
open import Agda.Builtin.Char using (Char)

ends : List Char
ends = primStringToList "\xffff\x10000\x103ff\x10400\x10ffff"

rebuilt : String
rebuilt = primStringFromList ends

shown : String
shown = primShowString rebuilt
|})
