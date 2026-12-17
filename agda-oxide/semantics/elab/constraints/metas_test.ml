let () =
  Test.describe "metas" @@ fun it ->
  it "should reuse absence only in the same closed meta store" (fun () ->
      let st = Term.create ~max_steps:500_000 () in
      st.faces <- { Term.no_faces with path = 0 };
      let kept = Term.fresh_meta st and solved = Term.fresh_meta st in
      st.metas.(solved).solution <- Some Term.set_zero;
      let closed = Metas.closed_store st (( = ) kept) in
      Test.assert_eq ~expected:false (closed ());
      Term.charge st 65536;
      Test.assert_eq ~expected:true (closed ());
      let after = Term.remaining_steps st in
      Test.assert_eq ~expected:true (closed ());
      Test.assert_eq ~expected:after (Term.remaining_steps st);
      let fresh = Term.fresh_meta st in
      Term.freeze_meta st fresh;
      Test.assert_eq ~expected:false (closed ());
      Term.charge st 65536;
      Test.assert_eq ~expected:false (closed ());
      st.metas.(fresh).solution <- Some Term.set_zero;
      Term.charge st 65536;
      Test.assert_eq ~expected:true (closed ());
      Term.retract st [ (fresh, None) ] ~count:(Term.meta_count st);
      Test.assert_eq ~expected:false (closed ());
      Term.charge st 65536;
      Test.assert_eq ~expected:false (closed ()));
  it "should charge a store survey before certifying closure" (fun () ->
      let st = Term.create ~max_steps:65536 () in
      st.faces <- { Term.no_faces with path = 0 };
      let kept = Term.fresh_meta st in
      let closed = Metas.closed_store st (( = ) kept) in
      Term.charge st 65536;
      Test.raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (closed ())));
  Metas_solutions_test.register it;
  Metas_inferred_levels_test.register it;
  Metas_inversion_test.register it;
  Metas_datatype_inference_test.register it;
  Metas_checks_test.register it;
  Metas_projection_solutions_test.register it;
  Metas_function_sorts_test.register it;
  Metas_endpoint_types_test.register it

let () = Metas_level_differential_test.run ()
