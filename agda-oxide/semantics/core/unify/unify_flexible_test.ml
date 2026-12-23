let require, assert_eq = Test.(require, assert_eq)
let variable = Unify_fixture_test.variable

module Flexible = Unify.Flexible

let register it =
  let side meta variables =
    let spine =
      List.rev_map
        (fun level -> Term.EApp { Term.operand_raw = variable level })
        variables
    in
    #{ Flexible.meta; spine; value = Term.VFlex (meta, spine) }
  in
  it "should prefer to solve ordinary, younger and local metavariables"
    (fun () ->
      let check ~kept ~mark expected =
        let st = Term.create () in
        let older = Term.fresh_meta st in
        let younger = Term.fresh_meta st in
        List.iter
          (fun index -> Term.keep_meta st [| older; younger |].(index))
          kept;
        st.signature_mark <- mark;
        let prefers left right =
          Flexible.prefers_right st (side left []) (side right [])
        in
        assert_eq ~expected (prefers older younger, prefers younger older)
      in
      check ~kept:[] ~mark:0 (false, false);
      check ~kept:[ 0 ] ~mark:0 (true, false);
      check ~kept:[ 1 ] ~mark:0 (false, true);
      check ~kept:[ 0; 1 ] ~mark:0 (true, false);
      (* The younger one belongs to the local signature. *)
      check ~kept:[] ~mark:1 (true, false);
      check ~kept:[ 1 ] ~mark:1 (false, true));
  it "should solve the side whose scope contains the other" (fun () ->
      let check swap =
        let st = Term.create () in
        let wide = Term.fresh_meta st in
        let narrow = Term.fresh_meta st in
        let wide_side = side wide [ 0; 1 ] in
        let narrow_side = side narrow [ 0 ] in
        require
          (if swap then Flexible.assign_either st 2 narrow_side wide_side
           else Flexible.assign_either st 2 wide_side narrow_side)
          "neither side was solved";
        assert_eq ~expected:(true, false)
          (Term.meta_solved st wide, Term.meta_solved st narrow)
      in
      check false;
      check true);
  it "should narrow only ordinary sides that no signature preserves" (fun () ->
      let narrowed ?(kept = false) ?(preserve = false) () =
        let st = Term.create () in
        let left = Term.fresh_meta st in
        let right = Term.fresh_meta st in
        if kept then Term.keep_meta st left;
        if preserve then st.preserved_meta_scopes <- [ left ];
        Flexible.narrow_to_shared st (side left [ 0; 1 ]) (side right [ 0; 2 ]);
        (Term.meta_solved st left, Term.meta_solved st right)
      in
      assert_eq ~expected:(true, true) (narrowed ());
      assert_eq ~expected:(false, true) (narrowed ~kept:true ());
      assert_eq ~expected:(false, false) (narrowed ~preserve:true ()))
