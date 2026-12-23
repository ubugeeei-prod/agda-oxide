let () =
  Test.describe "intrinsic bindings" @@ fun it ->
  it "should reject unknown operations after checking the declared type"
    (fun () ->
      Source_cases.rejects ~bare:true
        {|module Demo where
primitive primNoSuchOp : Set
|}
        "unsupported: primitive primNoSuchOp");
  Intrinsic_request_test.register it;
  Intrinsic_shapes_test.register it;
  Text_primitives_test.register it;
  Float_primitives_test.register it;
  Interval_primitives_test.register it;
  Glue_primitives_test.register it;
  Reflection_primitives_test.register it
