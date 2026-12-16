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
      (* A different head is never compared by its arguments. *)
      assert_eq ~expected:true
        (match
           Unify.equate st 2
             (call 7 [ Term.VRigid (0, []) ] (Term.VRigid (0, [])))
             (call 8 [ Term.VRigid (0, []) ] (Term.VRigid (1, [])))
         with
        | () -> false
        | exception Term.Mismatch -> true))
