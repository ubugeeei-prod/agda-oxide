(* For [forward e (refl _)] the target can determine both endpoints
   before reflexivity identifies their images. Require the record to
   carry the input and result as its last two parameters. *)
let pending_endpoint = function
  | Mixfix.Leaf
      {
        Parse.form =
          Parse.Paren
            { form = Parse.Raw_app [ _; { form = Parse.Underscore; _ } ]; _ };
        _;
      }
  | Mixfix.Apply (_, [ Mixfix.Leaf { form = Parse.Underscore; _ } ]) ->
      true
  | _ -> false

let projection_target (e : Session.state) (ctx : Context.t) operands result
    expected =
  match operands with
  | Head_operands.Plan.Waiting (proof, input, false, false)
    :: Head_operands.Plan.Waiting (_, record, false, false)
    :: _
    when pending_endpoint proof.arg_tree -> (
      match (Eval.force e.core result, Eval.force e.core record) with
      | Term.VFlex _, Term.VDef (id, Term.EApp output :: Term.EApp domain :: _)
        when id <> Term.erased -> (
          match (Session.datatype_of e id, Eval.force e.core expected) with
          | ( Some { Term.record = true; _ },
              ( Term.VRigid (_, Term.EApp _ :: Term.EApp _ :: _)
              | Term.VDef (_, Term.EApp _ :: Term.EApp _ :: _) ) )
            when Unify.convertible e.core ctx.level result
                   (Eval.force_operand e.core output)
                 && Unify.convertible e.core ctx.level input
                      (Eval.force_operand e.core domain) ->
              ignore (Unify.try_equate e.core ctx.level result expected)
          | _ -> ())
      | _ -> ())
  | _ -> ()

(* In [make f _ section retraction] checking the forward map without
   its codomain can specialize a field at fresh implicit arguments.
   Compare the record first only if none of the four operands occurs
   in the result. The ordinary application still checks both maps,
   both laws and the full result. *)
let inverse_target (e : Session.state) (ctx : Context.t) expected type_
    arguments =
  let visible (b : Term.binder) =
    b.visibility = Term.Explicit && not (b.erased || b.irrelevant)
  in
  let written (a : Operators.argument) =
    a.arg_visibility = Term.Explicit
    && a.arg_checker = None && a.arg_name = None && a.arg_binders = []
  in
  match (arguments, type_) with
  | ( [
        forward;
        ({ Operators.arg_tree = Mixfix.Leaf { form = Parse.Underscore; _ }; _ }
         as inverse);
        section;
        retraction;
      ],
      Term.VPi
        ( f,
          Term.VPi (input, _, _),
          {
            Term.env;
            body =
              Term.Pi
                ( g,
                  Term.Pi (output, _, _),
                  Term.Pi (s, left, Term.Pi (r, right, result)) );
          } ) )
    when visible f && visible g && visible input && visible output && visible s
         && visible r && written forward && written inverse && written section
         && written retraction
         && Head_order.has_lambda forward
         && e.core.operand_capture = None
         && not (Eval.rewriting_active e.core) -> (
      let budget = ref 512 in
      let reads mask term =
        let bits = Term.term_reads budget 0 term in
        bits >= 0 && bits land mask = mask
      in
      if
        Term.term_reads budget 0 result land 15 = 0
        && reads 3 left && reads 6 right
      then
        let dummy = { Term.operand_raw = Term.VDef (Term.erased, []) } in
        let actual =
          Eval.eval e.core (dummy :: dummy :: dummy :: dummy :: env) result
        in
        match (Eval.force e.core actual, Eval.force e.core expected) with
        | Term.VDef (id, _ :: _ :: _), Term.VDef (other, _)
          when id >= 0 && id = other && Term.eta_record e.core id ->
            ignore (Unify.try_equate e.core ctx.level actual expected)
        | _ -> ())
  | _ -> ()
