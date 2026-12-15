let check compare =
  Test.describe "String formatting" @@ fun it ->
  it "should terminate decimal escapes before a digit" (fun () ->
      compare ~expected:[ "quoted" ]
        {|open import Agda.Builtin.String using (String; primShowString)

quoted : String
quoted = primShowString "\128\&9"
|})
