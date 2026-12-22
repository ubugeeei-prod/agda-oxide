let require, raises, fail, assert_eq = Test.(require, raises, fail, assert_eq)
let x = Term.VRigid (0, [])
let blocked args = Term.VBlocked (Term.erased, Term.spine_of args, Term.rigid)

(* A proof that repeats one subterm at every level. *)
let rec tree = function
  | 0 -> x
  | n ->
      let child = tree (n - 1) in
      blocked [ child; child ]

let long shared = blocked [ x; x; x; x; x; x; shared; shared ]

let session eval_mode =
  let st = Term.create ~eval_mode () in
  st.call_inference <- Term.Unique;
  (st, Term.fresh_meta st)

let modes = [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]

let register it =
  it "should share a repeated proof without expanding it first" (fun () ->
      let check eval_mode =
        let st, meta = session eval_mode in
        (* The expansion would have 2^60 leaves. *)
        match Unify.Solutions.full_body st meta 1 (long (tree 60)) with
        | Term.App (Term.App (_, left), right) ->
            require (left == right) "duplicated a shared argument";
            assert_eq ~expected:0 st.depth
        | _ -> fail "missing argument"
      in
      List.iter check modes);
  it "should count the expansion at its exact limit" (fun () ->
      let fits = Unify.Solutions.expands_within in
      (* Six variables, two children and the application itself. *)
      let value = long x in
      assert_eq ~expected:true (fits 9 value);
      assert_eq ~expected:false (fits 8 value);
      let call = Term.VCall (0, Term.spine_of [ x; x ], tree 60) in
      assert_eq ~expected:true (fits 3 call);
      let lambda =
        Term.VLam
          ( Term.explicit "x",
            { Term.env = [ { Term.operand_raw = tree 60 } ]; body = Term.Var 0 }
          )
      in
      assert_eq ~expected:false (fits 65536 lambda));
  it "should rename within the budget and charge only its steps" (fun () ->
      let check eval_mode =
        let st, meta = session eval_mode in
        let value = long (tree 4) in
        let before = st.Term.fuel in
        let body = Unify.Solutions.full_body st meta 1 value in
        let spent = before - st.fuel in
        assert_eq ~expected:true (spent >= 0 && spent < 4096);
        require
          (Term.equal_terms (Rename.rename_full st meta 1 value) body)
          "the budget changed the solution"
      in
      List.iter check modes);
  it "should refuse a variable outside the context" (fun () ->
      let check eval_mode =
        let st, meta = session eval_mode in
        let before = st.Term.fuel in
        raises ~expected:"escape"
          ~matches:(function Exit -> true | _ -> false)
          (fun () ->
            ignore
              (Unify.Solutions.full_body st meta 1 (long (Term.VRigid (1, [])))));
        assert_eq ~expected:true (before - st.fuel < 4096)
      in
      List.iter check modes)
