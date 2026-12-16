let assert_eq, fail = Test.(assert_eq, fail)

(* A balanced neutral tree of the given depth. Each copy shares its own
   subtrees, but two copies share nothing, so a structural comparison of
   two copies visits every path. *)
let rec tree depth =
  if depth = 0 then Term.VRigid (0, [])
  else
    let child = { Term.operand_raw = tree (depth - 1) } in
    Term.VRigid (1, [ Term.EApp child; Term.EApp child ])

let call id arguments result =
  Term.VCall
    ( id,
      List.rev_map
        (fun value -> Term.EApp { Term.operand_raw = value })
        arguments,
      result )

let register it =
  it "should contract only a complete eta expansion of the same meta" (fun () ->
      let module Fixture = Unify_fixture_test in
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let field name = (name, false, fun _ -> Fixture.set) in
        let data, constructor =
          Fixture.record_fixture st ~name:"Pair" ~parameters:0 Fixture.set
            (fun id ->
              Term.Pi
                ( Term.explicit "a",
                  Fixture.set,
                  Term.Pi (Term.explicit "b", Fixture.set, Term.Def id) ))
            [ field "first"; field "last" ]
        in
        let info = Term.datatype_info st data in
        let m = Term.fresh_meta st and n = Term.fresh_meta st in
        let variable = Fixture.variable 0 in
        let component meta i =
          Term.VFlex
            ( meta,
              [
                Term.EProj (i, info.projections.(i));
                Term.EApp { Term.operand_raw = variable };
              ] )
        in
        let compare a b =
          let record = Term.VCon (constructor, Fixture.cells [ b; a ]) in
          let result =
            Unify.trial ~commit:false st (fun () ->
                Unify.unify_argument st Unify.Solve 1 record variable)
          in
          assert_eq ~expected:false (Term.meta_solved st m);
          assert_eq ~expected:false (Term.meta_solved st n);
          assert_eq ~expected:[] st.postponed;
          result
        in
        let a = component m 0 and b = component m 1 in
        assert_eq ~expected:Unify.Fits (compare a b);
        assert_eq ~expected:Unify.Waits (compare b a);
        assert_eq ~expected:Unify.Waits (compare a (component n 1));
        assert_eq ~expected:Unify.Waits (compare a a);
        st.call_inference <- Term.Unique;
        assert_eq ~expected:Unify.Waits (compare a b)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should equate retained calls with the same arguments before unfolding"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let expensive () = Unify.equate st 2 (tree 40) (tree 40) in
      (match expensive () with
      | () -> fail "two unfolded copies compared within the budget"
      | exception Term.Resource_exhausted _ -> ());
      let st = Term.create ~max_steps:4096 () in
      Unify.equate st 2
        (call 7 [ Term.VRigid (0, []) ] (tree 40))
        (call 7 [ Term.VRigid (0, []) ] (tree 40)));
  it "should read solved metavariables among the arguments" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let meta = Term.fresh_meta st in
      let closed = Term.VSort (Term.VUniverse Term.zero_level) in
      Unify.equate st 0 (Term.VFlex (meta, [])) closed;
      assert_eq ~expected:true (Term.meta_solved st meta);
      Unify.equate st 2
        (call 7 [ Term.VFlex (meta, []) ] (tree 40))
        (call 7 [ closed ] (tree 40)));
  it "should compare the unfolded values when the arguments differ" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      Unify.equate st 2
        (call 7 [ Term.VRigid (0, []) ] (Term.VRigid (1, [])))
        (call 7 [ Term.VRigid (1, []) ] (Term.VRigid (1, [])));
      assert_eq ~expected:true
        (match
           Unify.equate st 2
             (call 7 [ Term.VRigid (0, []) ] (Term.VRigid (0, [])))
             (call 7 [ Term.VRigid (1, []) ] (Term.VRigid (1, [])))
         with
        | () -> false
        | exception Term.Mismatch -> true);
      (* Agda distinguishes the two float zeros, unlike OCaml's [=]. *)
      let zero sign = Term.VLit (Term.Float (Float.copy_sign 0. sign)) in
      assert_eq ~expected:true
        (match
           Unify.equate st 2
             (call 7 [ zero 1. ] (zero 1.))
             (call 7 [ zero (-1.) ] (zero (-1.)))
         with
        | () -> false
        | exception Term.Mismatch -> true);
      (* A different head is never compared by its arguments. *)
      assert_eq ~expected:true
        (match
           Unify.equate st 2
             (call 7 [ Term.VRigid (0, []) ] (Term.VRigid (0, [])))
             (call 8 [ Term.VRigid (0, []) ] (Term.VRigid (1, [])))
         with
        | () -> false
        | exception Term.Mismatch -> true))
