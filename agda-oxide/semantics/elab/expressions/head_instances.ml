module Order = Head_order

(* In a record law [λ i (x , q) → q i], the carrier determines
   whether the field q is a path or an ordinary function. *)
let rec pattern_lambda core (atom : Parse.expr) =
  match atom.form with
  | Parse.Paren inner ->
      Term.tick core;
      pattern_lambda core inner
  | Parse.Lambda (params, _) ->
      List.exists
        (fun (param : Parse.binding) ->
          Term.tick core;
          param.visibility = Parse.Explicit && param.pattern <> None)
        params
  | _ -> false

(* Preserve planning across the instance for clauses, do continuations
   and cubical record laws whose binders need the result type. *)
let continue (e : Session.state) ctx expected argument rest =
  Order.has_clauses argument
  ||
  match rest with
  | [ { Operators.arg_binders = _ :: _; arg_checker = Some _; _ } ] -> true
  | [ { Operators.arg_visibility = Explicit; arg_checker = None; _ } ]
    when Options.cubical e.options <> `None
         && Head_operands.macro_operand e ctx argument
         && Option.is_some (Session.path_type e expected) ->
      true
  | _ when Options.cubical e.options <> `None -> (
      let pattern (a : Operators.argument) =
        Term.tick e.core;
        match a with
        | {
         arg_visibility = Explicit;
         arg_tree = Mixfix.Leaf atom;
         arg_checker = None;
         _;
        } ->
            pattern_lambda e.core atom
        | _ -> false
      in
      (pattern argument || List.exists pattern rest)
      &&
      match Eval.force e.core expected with
      | Term.VDef (id, _) when id >= 0 -> (
          match Session.datatype_of e id with
          | Some { Term.record = true; defined = true; _ } -> true
          | _ -> false)
      | _ -> false)
  | _ -> false

let proof_chain (e : Session.state) ctx expected first proof last =
  let plain (a : Operators.argument) =
    a.arg_visibility = Term.Explicit
    && a.arg_name = None && a.arg_binders = [] && a.arg_checker = None
  in
  Options.cubical e.options <> `None
  && plain first && plain proof && plain last
  && Head_operands.macro_operand e ctx proof
  && (Option.is_some (Session.path_type e expected)
     || Option.is_some (Head_operands.open_relation e expected))

let applied_pattern (e : Session.state) (first : Operators.argument)
    (last : Operators.argument) =
  let plain (a : Operators.argument) =
    a.arg_visibility = Term.Explicit
    && a.arg_name = None && a.arg_binders = [] && a.arg_checker = None
    && Order.operand a
  in
  Options.cubical e.options <> `None
  && plain first && plain last
  &&
  match last.arg_tree with
  | Mixfix.Apply (_, args) ->
      List.exists
        (fun arg ->
          Term.tick e.core;
          match arg with Mixfix.Leaf a -> pattern_lambda e.core a | _ -> false)
        args
  | Mixfix.Leaf { Parse.form = Parse.Raw_app args; _ } ->
      List.exists
        (fun a ->
          Term.tick e.core;
          pattern_lambda e.core a)
        args
  | _ -> false

(* In [f $ build ... (λ i (x , q) → ...)], resolving the application
   instance can expose a nondependent result. Let the target determine
   the input to [build] before checking its pattern lambda. *)
let independent (e : Session.state) (ctx : Context.t) term type_ =
  (match Eval.force e.core type_ with
  | Term.VBlocked (_, _, blocker) when blocker >= 0 ->
      ignore (Instances.resolve_index e term blocker)
  | _ -> ());
  match Eval.force e.core type_ with
  | Term.VPi (binder, domain, body)
    when binder.visibility = Term.Explicit
         && not (binder.erased || binder.irrelevant) ->
      let result = Eval.instantiate e.core body (Term.VRigid (ctx.level, [])) in
      if
        Session.mentions e
          (Session.bind e ctx "" binder domain)
          ctx.level result
      then None
      else
        Some (domain, Eval.instantiate e.core body (Term.VDef (Term.erased, [])))
  | _ -> None
