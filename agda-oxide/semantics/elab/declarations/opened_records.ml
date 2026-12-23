(* Opening a record: its module takes the parameters of the record and then the
   receiver. *)

(* Any direct member can supply the record module's telescope, including
   a method sorted before the first field. Its final module parameter is
   the receiver. Look only through the remaining module binders. *)
let is_method e parameters type_ =
  let rec record = function
    | Term.App (fn, _) ->
        Term.tick e.Session.core;
        record fn
    | Term.Def id when id >= 0 -> (
        match Session.datatype_of e id with
        | Some data -> data.Term.record
        | None -> false)
    | _ -> false
  in
  let rec receiver n = function
    | Term.Pi (_, _, body) when n > 1 ->
        Term.tick e.core;
        receiver (n - 1) body
    | Term.Pi ({ visibility = Term.Explicit; _ }, domain, _) -> record domain
    | _ -> false
  in
  receiver parameters type_

(* The type of a signature after [count] binders. *)
let rec codomain core count = function
  | type_ when count = 0 -> Some type_
  | Term.Pi (_, _, body) ->
      Term.tick core;
      codomain core (count - 1) body
  | _ -> None

(* The checked type of the receiver [atom]: a variable of the telescope, at
   [index], or a field of the record under construction. *)
let receiver_type (e : Session.state) (ctx : Session.ctx) atom index =
  if index >= 0 then
    let type_ = List.nth ctx.telescope index in
    if Lazy.is_val type_ then Some (Lazy.force type_) else None
  else
    let is_own_field id =
      match (e.field_record, Session.Ids.find_opt e.session.fields id) with
      | Some (owner, level), Some (record, _) ->
          owner = record && level + 1 = ctx.level
      | _ -> false
    in
    match Session.named_entity e ctx atom with
    | Some (Session.Global { id; prefix; _ })
      when prefix = ctx.level && is_own_field id ->
        codomain e.core prefix (Term.global e.core id).type_
    | _ -> None

let is_defined term =
  match Term.spine_view [] term with Term.Def _, _ -> true | _ -> false

(* While checking a record, the receiver of an open can be a field in
   the telescope or a projection of the record under construction. Its
   checked type gives the hidden parameters directly. The ordinary
   application checker still checks the explicit receiver. *)
let parameters (e : Session.state) (ctx : Session.ctx) contents head count
    arguments =
  let core = e.core in
  match (contents.Scope.telescope, head, arguments) with
  | ( None,
      Term.Def projection,
      [ Mixfix.Leaf ({ Parse.form = Parse.Ident; first; last; _ } as atom) ] )
    when first = last && count > 1
         && core.operand_capture = None
         && (not (Eval.rewriting_active core))
         && List.for_all Fun.id ctx.bound -> (
      let index = Context.lookup ctx (Session.text e first) in
      (* The receiver's type is written outside its own binder. *)
      let shift =
        Quotation.map_variables ~lambda_annotations:true core
          (fun bound variable -> Term.Var (bound + variable + index + 1))
      in
      let of_record record type_ =
        match Term.spine_view [] type_ with
        | Term.Def id, parameters
          when id = record
               && List.length parameters + 1 = count
               && List.exists is_defined parameters ->
            Some (List.map shift parameters)
        | _ -> None
      in
      match Session.Ids.find_opt e.session.fields projection with
      | Some (record, _) ->
          Option.bind (receiver_type e ctx atom index) (of_record record)
      | None -> None)
  | _ -> None
