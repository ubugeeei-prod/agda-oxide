(* Wait only for actions that need an instance themselves. *)
let waits_for_section ~leading e ctx name origin args expected =
  Lambda_waits.waits_for_section ~leading e expected
  &&
  match Operators.operator_entry e ctx name origin with
  | Some { entity = Session.Constructors [ { constructor; _ } ]; _ }
    when not leading ->
      (* A pair section needs its expected family before its second
         field supplies a domain. An indexed constructor can supply its own. *)
      Term.eta_record e.core
        (Session.constructor_of e constructor).Term.datatype
  | Some { entity = Session.Global { id; prefix; _ }; _ } ->
      let op = Term.global e.core id in
      let rec explicit ty =
        Term.tick e.core;
        match ty with
        | Term.Pi ({ visibility = Term.Implicit; _ }, _, body) -> explicit body
        | _ -> ty
      in
      let ty = explicit op.type_ in
      let needs_instance =
        match ty with
        | Term.Pi ({ visibility = Term.Explicit; _ }, _, _) -> false
        | _ -> true
      in
      (* In [cong (p ∙_) q], composition gives the missing path domain. *)
      let path = function
        | Term.App (Term.App (Term.App (Term.App (Term.Def id, _), _), _), _) ->
            Session.builtin e "PATH" = Some id
            || Session.builtin e "PATHP" = Some id
        | _ -> false
      in
      let paths =
        match ty with
        | Term.Pi
            ( { visibility = Term.Explicit; _ },
              a,
              Term.Pi ({ visibility = Term.Explicit; _ }, b, _) ) ->
            path a && path b
        | _ -> false
      in
      (* Check the hole in [cong (_ ·_) p] before the endpoints of [p]. *)
      let hole =
        match args with
        | [ Mixfix.Leaf { Parse.form = Parse.Underscore; _ } ] -> true
        | _ -> false
      in
      let function_ =
        match Eval.force e.core expected with Term.VPi _ -> true | _ -> false
      in
      if
        prefix > 0
        && (function_ || e.core.call_inference = Term.Lossy)
        && Expression_relations.binary_method ~hidden:function_ e.core prefix
             op.type_
      then false
      else if leading then (not hole) || needs_instance || not function_
      else
        (not
           (paths || Expression_relations.binary_relation e ctx op.type_value))
        && ((not hole)
            && (e.generalizing = None || e.instance_obligations = [])
           || needs_instance)
  | _ -> true

(* The operator and tree of an operand that should wait until a later one
   fixes its type. *)
let waiting_operand (e : Session.state) ctx (tree : Parse.expr Mixfix.tree)
    expected =
  match tree with
  | Mixfix.Apply (Mixfix.Leaf head, _)
    when Expression_waiting.waits_for_variable_type e ctx tree ->
      Some (head, tree)
  | _ when Options.cubical e.options = `None -> None
  | Mixfix.Leaf
      {
        form = Parse.Paren ({ form = Parse.Raw_app [ _; _; _ ]; _ } as inner);
        _;
      }
    when e.instance_obligations <> []
         &&
         match Eval.force e.core expected with
         | Term.VFlex _ -> true
         | _ -> false -> (
      match Operators.tree_of e ctx inner with
      | Mixfix.Operator (_, ({ form = Parse.Ident; _ } as op), [ _; arg ]) as
        action
        when Expression_waiting.waits_for_action e ctx expected arg ->
          Some (op, action)
      | _ -> None)
  | Mixfix.Section (Mixfix.Before, name, ({ form = Parse.Ident; _ } as op), args)
    when e.defer_local_types
         && waits_for_section ~leading:true e ctx name op args expected ->
      Some (op, tree)
  | Mixfix.Section (Mixfix.After, name, ({ form = Parse.Ident; _ } as op), args)
    when waits_for_section ~leading:false e ctx name op args expected ->
      Some (op, tree)
  | Mixfix.Operator
      ( _,
        ({ form = Parse.Ident; _ } as op),
        [
          _;
          ( Mixfix.Section (Mixfix.After, _, _, _)
          | Mixfix.Leaf { form = Parse.Paren { form = Parse.Lambda _; _ }; _ }
          | Mixfix.Leaf { form = Parse.Lambda _; _ } );
        ] )
    when Expression_waiting.open_map e ctx expected ->
      Some (op, tree)
  | Mixfix.Operator (_, ({ form = Parse.Ident; _ } as op), [ _; arg ])
    when Expression_waiting.waits_for_relation e ctx arg
         || Expression_waiting.waits_for_action e ctx expected arg
         || Expression_waiting.waits_for_map e ctx expected ->
      Some (op, tree)
  | _ -> None
