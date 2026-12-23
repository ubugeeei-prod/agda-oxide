let describe, assert_eq = Test.(describe, assert_eq)
let substitute, captures = Quotation.(substitute, captures)

let () =
  describe "written terms" @@ fun it ->
  let lambda body = Term.Lam (Term.explicit "x", body) in
  it "should move substituted arguments under the binders of a body" (fun () ->
      let core = Term.create () in
      (* The inner lambda moves the argument up by one, and the variable
         outside the redex loses the binder that was consumed. *)
      assert_eq
        ~expected:(lambda (Term.App (Term.var 3, Term.var 2)))
        (substitute core
           [ Term.var 2 ]
           (lambda (Term.App (Term.var 1, Term.var 3)))));
  it "should put the newest argument at variable zero" (fun () ->
      let core = Term.create () in
      assert_eq
        ~expected:(Term.App (Term.var 7, Term.var 5))
        (substitute core
           [ Term.var 7; Term.var 5 ]
           (Term.App (Term.var 0, Term.var 1))));
  it "should look only into the captures that a body uses" (fun () ->
      let core = Term.create () in
      let cell slot = { Term.operand_raw = Term.VRigid (slot, []) } in
      let closure index =
        { Term.env = [ cell 4; cell 8 ]; body = Term.var index }
      in
      let withheld value = value = Term.VRigid (8, []) in
      assert_eq ~expected:[ false; false; true ]
        (List.map
           (fun index -> captures core withheld (closure index))
           [ 0; 1; 2 ]))
