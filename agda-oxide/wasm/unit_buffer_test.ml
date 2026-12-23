let check compare =
  Test.describe "String buffer" @@ fun it ->
  it "should keep every unit when the buffer grows past its first 64" (fun () ->
      compare ~expected:[ "long"; "shown" ]
        {|open import Agda.Builtin.String using (String; primShowString)

long : String
long = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef𝔸0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"

shown : String
shown = primShowString long
|})
