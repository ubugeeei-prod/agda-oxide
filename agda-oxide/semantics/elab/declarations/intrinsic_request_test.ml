let register it =
  it "should require a bound float type before installing addition" (fun () ->
      Source_cases.rejects ~bare:true
        {|module Demo where
primitive primFloatPlus : Set
|}
        "primitive needs the FLOAT builtin")
