let assert_eq = Test.assert_eq

let set, set_value, variable, eval =
  Unify_fixture_test.(set, set_value, variable, eval)

let call id arguments unfolded =
  Term.VCall (id, Term.spine_of arguments, unfolded)

let register it =
  it "should answer from the arguments of a call" (fun () ->
      let st = Term.create () in
      let within value = Unify.RigidSupport.within st 2 [ 0 ] value in
      let retained x = call 0 [ variable x ] set_value in
      assert_eq ~expected:true (within (retained 0));
      assert_eq ~expected:false (within (retained 1));
      (* A variable bound inside the value is not free in it. *)
      assert_eq ~expected:true (within (retained 2)));
  it "should agree with the walk that unfolds calls when it answers true"
    (fun () ->
      let st = Term.create () in
      let arrow = Term.Pi (Term.explicit "x", set, set) in
      let family =
        Term.add_global st ~name:"F" ~type_:arrow ~type_value:(eval st [] arrow)
          Term.Axiom
      in
      let applied x = Term.VDef (family, Term.spine_of [ variable x ]) in
      List.iter
        (fun x ->
          let value = call family [ variable x ] (applied x) in
          let within = Unify.RigidSupport.within st 2 [ 0 ] value in
          let outside = Unify.rigid_outside st 2 [ 0 ] value in
          assert_eq ~expected:(not within) outside)
        [ 0; 1 ]);
  it "should give up on a value with too many nodes" (fun () ->
      let st = Term.create () in
      let rec nested n =
        if n = 0 then variable 0 else call 0 [ nested (n - 1) ] set_value
      in
      let within value = Unify.RigidSupport.within st 1 [ 0 ] value in
      assert_eq ~expected:true (within (nested 32));
      assert_eq ~expected:false (within (nested 256)))
