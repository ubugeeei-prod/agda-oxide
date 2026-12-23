let assert_eq, fail = Test.(assert_eq, fail)
let set, add, transport_fixture = Eval_fixture_test.(set, add, transport_fixture)
let variable index = Term.VRigid (index, [])

let register it =
  let la = variable 0 and lt = variable 1 and base = variable 2 in
  let family = variable 3 and equiv = variable 4 and point = variable 5 in
  let open_face = variable 6 and element = variable 7 in
  let glued st glue arity =
    let ignored = List.init (arity - 1) (fun _ -> la) in
    Eval.apply_global st glue (ignored @ [ base ])
  in
  (* A neutral element is final. A metavariable can still become a glued
     element, so the eliminator waits for it. *)
  let check_stuck st id unglue =
    (match unglue open_face element with
    | Term.VDef (head, _) -> assert_eq ~expected:id head
    | _ -> fail "expected a neutral eliminator");
    let meta = Term.fresh_meta st in
    match unglue open_face (Term.VFlex (meta, [])) with
    | Term.VBlocked (head, _, blocker) ->
        assert_eq ~expected:(id, meta) (head, blocker)
    | _ -> fail "expected a waiting eliminator"
  in
  it "should unglue to the image on the face and to the base elsewhere"
    (fun () ->
      let st = Term.create () in
      let names, _ = transport_fixture st in
      let equiv_fun = add st "forward" set Term.Axiom in
      let glue = add st "glue" set Term.Axiom in
      let id =
        add st "unglue" set
          (Term.Primitive (Term.Kan (Term.Unglue { equiv_fun; glue }, names)))
      in
      let unglue ?(rest = []) face element =
        Eval.apply_global st id
          ([ la; lt; base; face; family; equiv; element ] @ rest)
      in
      let total = Term.VDef (names.Term.endpoints.one, []) in
      let constructed = glued st glue 8 in
      assert_eq ~expected:base (unglue open_face constructed);
      assert_eq ~expected:(Eval.apply st base point)
        (unglue ~rest:[ point ] open_face constructed);
      (* The constructor does not matter where the face holds. *)
      assert_eq
        ~expected:
          (Eval.glue_image st equiv_fun la lt base family equiv constructed)
        (unglue total constructed);
      check_stuck st id (fun face element -> unglue face element));
  it "should transport back from the final type of a universe composition"
    (fun () ->
      let st = Term.create () in
      let names, transport = transport_fixture st in
      let glue = add st "glueU" set Term.Axiom in
      let id =
        add st "unglueU" set
          (Term.Primitive
             (Term.Kan (Term.Unglue_universe { transport; glue }, names)))
      in
      let level = Term.zero_level in
      let unglue face element =
        Eval.apply_global st id [ level; face; family; equiv; element ]
      in
      let total = Term.VDef (names.Term.endpoints.one, []) in
      let constructed = glued st glue 6 in
      assert_eq ~expected:base (unglue open_face constructed);
      let read value = Eval.quote st 8 value in
      assert_eq
        ~expected:
          (read
             (Eval.transport_back st names transport level family constructed))
        (read (unglue total constructed));
      check_stuck st id unglue)
