let register it =
  it "should bind abstracted metavariables outside the term's own binders"
    (fun () ->
      let app fn argument = Term.App (fn, argument) in
      let lam body = Term.Lam (Term.explicit "x", body) in
      let abstract ?depth ~arity metas term =
        Generalization.abstract_metas ?depth ~arity metas term
      in
      (* The first metavariable is the outermost binder. *)
      Test.assert_eq
        ~expected:(app (Term.Var 1) (Term.Var 0))
        (abstract ~arity:0 [ 7; 9 ] (app (Term.Meta 7) (Term.Meta 9)));
      (* The arguments for the context disappear; the others stay. *)
      Test.assert_eq
        ~expected:(lam (app (Term.Var 1) (Term.Var 0)))
        (abstract ~arity:1 [ 7 ]
           (lam (app (app (Term.Meta 7) (Term.Var 1)) (Term.Var 0))));
      (* A variable of the context moves under the new binders. *)
      Test.assert_eq ~expected:(Term.Var 5)
        (abstract ~arity:0 [ 7; 9 ] (Term.Var 3));
      Test.assert_eq ~expected:(Term.Var 3)
        (abstract ~depth:4 ~arity:0 [ 7; 9 ] (Term.Var 3));
      (* Too few arguments cannot stand for the application. *)
      Test.assert_eq ~expected:(Term.Meta 7)
        (abstract ~arity:1 [ 7 ] (Term.Meta 7)))
