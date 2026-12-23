let assert_eq = Test.assert_eq
let set, set_value = Unify_fixture_test.(set, set_value)

let register it =
  let family st =
    Term.add_global st ~name:"F" ~type_:set ~type_value:set_value Term.Axiom
  in
  let node id parts = Term.VDef (id, Term.spine_of parts) in
  let literal n = Term.VLit (Term.Nat (Sys.opaque_identity n)) in
  (* A graph with one node per level, whose tree doubles at each. *)
  let rec doubled part n leaf =
    if n = 0 then part [ leaf ]
    else
      let inner = doubled part (n - 1) leaf in
      part [ inner; inner ]
  in
  it "should compare a repeated argument once" (fun () ->
      let steps n =
        let st = Term.create () in
        let id = family st in
        let left = doubled (node id) n (literal 1)
        and right = doubled (node id) n (literal 1) in
        let before = st.Term.fuel in
        Unify.equate st 0 left right;
        before - st.fuel
      in
      assert_eq ~expected:true (steps 200 < 3 * steps 100));
  it "should still find a difference under repeated arguments" (fun () ->
      let st = Term.create () in
      let id = family st in
      let graph leaf = doubled (node id) 40 (literal leaf) in
      assert_eq ~expected:false (Unify.convertible st 0 (graph 1) (graph 2));
      (* Neighbors on one side only are two different comparisons. *)
      let one = node id [ literal 1 ] in
      let same = node id [ one; one ]
      and mixed = node id [ node id [ literal 1 ]; node id [ literal 2 ] ] in
      assert_eq ~expected:false (Unify.convertible st 0 same mixed);
      assert_eq ~expected:false (Unify.convertible st 0 mixed same));
  it "should share a repeated argument in a solution" (fun () ->
      let st = Term.create () in
      let id = family st in
      let hole = Term.VFlex (Term.fresh_meta st, []) in
      let value = doubled (node id) 60 (literal 1) in
      Unify.equate st 0 hole value;
      Unify.equate st 0 hole value;
      assert_eq ~expected:true (Unify.convertible st 0 value hole))
