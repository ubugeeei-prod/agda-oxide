let register it =
  it "should erase a constructor alias once and preserve the candidate order"
    (fun () ->
      let constructors = Session.plain_constructors [ 8; 3; 5 ] in
      let erased = Session.erase_alias constructors in
      Test.assert_eq ~expected:erased (Session.erase_alias erased);
      match Session.alias_target erased with
      | Session.Constructors uses ->
          Test.assert_eq ~expected:[ 8; 3; 5 ] (Session.constructor_ids uses)
      | _ -> Test.fail "lost the original constructors")
