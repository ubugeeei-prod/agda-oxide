(* An indexed result can expose its datatype only after computing its
   index. Resolve just the instance blocking that computation, as
   for an indexed function applied to its next argument. *)
let rec force_indexed_type e type_ =
  match Eval.force e.Session.core type_ with
  | Term.VBlocked (_, _, blocker)
    when blocker >= 0 && Instances.resolve_blocker e blocker ->
      Term.tick e.core;
      force_indexed_type e type_
  | type_ -> type_

(* The type of [record] in this context: at the module parameters that a
   projection shares with it, and at metavariables for the others. *)
let open_record_type (e : Session.state) ctx token record =
  let info = Option.get (Session.datatype_of e record) in
  (* Prefix and postfix projections share module parameters. *)
  let shared = Session.shared_parameters e ctx record in
  let rec parameters slot record_type arguments =
    if slot = info.Term.parameters then List.rev arguments
    else
      match Eval.force e.core record_type with
      | Term.VPi (_, domain, closure) ->
          let argument =
            if slot < shared then Context.slot_value e.core ctx slot
            else Session.eval e ctx (Metas.typed_meta e ctx token domain)
          in
          parameters (slot + 1)
            (Eval.instantiate e.core closure argument)
            (argument :: arguments)
      | _ -> raise (Term.Internal "record parameter telescope")
  in
  let arguments = parameters 0 (Term.global e.core record).Term.type_value [] in
  Term.VDef (record, Term.spine_of arguments)

(* The type of the receiver of a projection, as far as the projection can
   determine it. *)
let receiver_type ~supplied (e : Session.state) ctx token type_ projection =
  match
    ( force_indexed_type e type_,
      Session.Ids.find_opt e.session.fields projection )
  with
  (* An earlier operand's equation can determine the record index. *)
  | Term.VBlocked (_, _, m), Some _
    when m >= 0 && (not supplied) && Term.postponed e.core <> [] ->
      Metas.retry_equations e;
      type_
  (* A unique projection can also determine a flexible receiver. *)
  | Term.VFlex _, Some (record, _) ->
      (* If the family needs a later operand, retain the equation
         for the ordinary retry and use the required record now. *)
      let required = open_record_type e ctx token record in
      Session.unify e ctx token type_ required;
      required
  | _ -> type_

(* [r .π]: the field [π] of a value of a record type. *)
let postfix_projection ?(supplied = false) (e : Session.state) ctx token term
    type_ projection =
  let module Names = Head_names in
  Names.erased_use e token projection;
  let type_ = receiver_type ~supplied e ctx token type_ projection in
  match
    (Eval.force e.core type_, Session.Ids.find_opt e.session.fields projection)
  with
  | Term.VDef (data, spine), Some (record, index) when record = data -> (
      if Session.Ids.mem e.session.irrelevant projection then
        Names.irrelevant_projection e token;
      let info = Option.get (Session.datatype_of e data) in
      let parameters =
        Context.take info.Term.parameters (Session.arguments_of_spine e spine)
      in
      let field =
        Names.sibling_field e data index term
          (Term.Proj (term, index, projection))
      in
      (* Keep the principal in the term. The type can need only the
         parameters, avoiding a transport before selection. *)
      let principal =
        Names.projection_principal ~supplied e ctx token record projection
          parameters
      in
      match Eval.force e.core principal with
      | Term.VPi (_, _, closure) ->
          let argument =
            if
              e.core.operand_capture = None
              && (not (Eval.rewriting_active e.core))
              && Eval.term_slots 0 closure.Term.body land 1 = 0
            then Term.VDef (Term.erased, [])
            else Session.eval e ctx term
          in
          (field, Eval.instantiate e.core closure argument)
      | _ -> raise (Term.Internal "expected a function type"))
  | other, _ ->
      let name = Term.short_name (Term.global e.core projection).Term.name in
      Session.fail e token
        (Printf.sprintf "%s is not a field of %s" name
           (Session.show e ctx other))

(* An overloaded projection: a name that fields with different projections
   share. Agda's [inferOrCheckProjApp] tells the candidates apart by the
   record type of the first visible argument, the principal argument, and
   refuses the name when that does not single out one projection. *)
let refuse_projection e token reason =
  Session.fail e token
    (Printf.sprintf "cannot resolve the overloaded projection %s: %s"
       (Session.text e token) reason)

(* The record that a type names, through a type made by applying a module.
   A type that is still unknown cannot choose: Agda waits for it, and agx
   refuses the name. *)
let principal_record e ctx token type_ =
  match force_indexed_type e type_ with
  | Term.VDef (data, _) when Option.is_some (Session.record_origin e data) ->
      Option.get (Session.record_origin e data)
  | Term.VFlex _ | Term.VBlocked _ ->
      refuse_projection e token
        "the type of its principal argument is not yet known"
  | other ->
      refuse_projection e token
        (Printf.sprintf
           "its principal argument has type %s, which is not a record type"
           (Session.show e ctx other))

(* An overloaded projection opened with [R {{...}}] already has a
   principal argument. Use the parameters of that record, including
   instance parameters, and check any written ones against them. *)
let project_known_instance ~check e ctx token origin projection_type principal
    type_ values before =
  let rec takes_instance values remaining =
    match (values, Eval.force e.Session.core remaining) with
    | [], Term.VPi ({ Term.visibility = Term.Instance; _ }, domain, _) ->
        Unify.convertible e.core ctx.Context.level domain type_
    | value :: rest, Term.VPi (binder, _, closure)
      when binder.visibility <> Term.Explicit ->
        Term.tick e.core;
        takes_instance rest (Eval.instantiate e.core closure value)
    | _ -> false
  in
  let rec parameters type_ values written =
    match (values, written) with
    | _, [] -> ()
    | [], argument :: _ ->
        Session.fail e
          (Operators.tree_token e argument.Operators.arg_tree)
          "[InvalidProjectionParameter] unexpected projection parameter"
    | value :: values, argument :: rest -> (
        Term.tick e.core;
        match Eval.force e.core type_ with
        | Term.VPi (binder, domain, closure) ->
            let matches =
              binder.visibility = argument.Operators.arg_visibility
              &&
              match argument.arg_name with
              | None -> true
              | Some name -> String.equal name binder.name
            in
            (if matches then
               let supplied =
                 let ctx = Context.argument_scope binder ctx in
                 Session.erased_position e binder.erased (fun () ->
                     check e ctx argument domain)
               in
               Session.unify e ctx
                 (Operators.tree_token e argument.arg_tree)
                 (Session.eval e ctx supplied)
                 value);
            parameters
              (Eval.instantiate e.core closure value)
              values
              (if matches then rest else written)
        | _ -> raise (Term.Internal "projection telescope"))
  in
  if not (takes_instance values projection_type) then None
  else (
    parameters projection_type values before;
    Some (postfix_projection ~supplied:true e ctx token principal type_ origin))

let instance_projection ~check e ctx token chosen projection_type principal
    type_ before =
  match Session.alias_target chosen with
  | Session.Global { id; prefix; _ } -> (
      match Session.Ids.find_opt e.Session.session.field_origins id with
      | Some (origin, position) when position >= prefix -> (
          match Eval.force e.core type_ with
          | Term.VDef (_, spine) when position = List.length spine ->
              let values =
                Context.drop prefix (Session.arguments_of_spine e spine)
              in
              project_known_instance ~check e ctx token origin projection_type
                principal type_ values before
          | _ -> None)
      | _ -> None)
  | _ -> None

(* The candidates that project from [record]. A candidate that still
   projects matches the fields of its record. One made from a given record
   value is a function. Where the context held the value of a record, as in
   that record's module, it is projection-like in Agda and projects from that
   record, unless it was made under --no-projection-like. Otherwise Agda's
   [getDefType] gives its whole type, with the parameters of the modules it
   is defined in, and it matches when its first argument has the record
   type. Copies of one projection count once, as the first of them. *)
let projection_for_record e token candidates record =
  let first_argument id =
    match Eval.force e.Session.core (Term.global e.core id).Term.type_value with
    | Term.VPi (_, domain, _) -> (
        match Eval.force e.core domain with
        | Term.VDef (data, _) -> Session.record_origin e data = Some record
        | _ -> false)
    | _ -> false
  in
  let matches candidate =
    match Session.alias_target candidate with
    | Session.Global { id; _ } -> (
        match Session.projection_origin e id with
        | Some origin -> (
            match Session.Ids.find_opt e.session.fields origin with
            | Some (found, _) when found = record -> Some origin
            | _ -> None)
        | None -> (
            match Session.Ids.find_opt e.session.field_scoped id with
            | Some (scoped, _)
              when not (Session.Ids.mem e.session.not_projection_like id) ->
                if scoped = record then
                  Some (Head_names.scoped_origin e record id)
                else None
            | _ -> if first_argument id then Some id else None))
    | _ -> None
  in
  (* Within its module, a copy given a variable for the record value takes
     that variable already, so a group stands for another of its copies
     where there is one. *)
  let bound candidate =
    match Session.alias_target candidate with
    | Session.Global { id; _ } -> Session.Ids.mem e.session.bound_copies id
    | _ -> false
  in
  let found =
    List.fold_left
      (fun found candidate ->
        match matches candidate with
        | Some key -> (
            match List.assoc_opt key found with
            | None -> (key, candidate) :: found
            | Some earlier when bound earlier && not (bound candidate) ->
                (key, candidate) :: List.remove_assoc key found
            | Some _ -> found)
        | None -> found)
      [] candidates
  in
  match found with
  | [] -> refuse_projection e token "no matching candidate found"
  | [ (_, candidate) ] -> Session.explicit_principal e candidate
  | found ->
      refuse_projection e token
        ("several matching candidates can be applied: "
        ^ String.concat ", "
            (List.rev_map
               (fun (key, _) -> (Term.global e.core key).Term.name)
               found))

(* An overloaded projection without a visible argument is chosen by the
   expected type: its first visible domain must be a record type, and the
   candidate is that record's own field. *)
let projection_for_expected e ctx token candidates expected =
  let rec visible ctx type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi (binder, domain, closure)
      when binder.Term.visibility <> Term.Explicit ->
        let inner = Session.bind e ctx "" binder domain in
        visible inner
          (Eval.instantiate e.core closure
             (Term.VRigid (ctx.Context.level, [])))
    | Term.VPi (_, domain, _) -> principal_record e ctx token domain
    | Term.VFlex _ | Term.VBlocked _ ->
        refuse_projection e token "its expected type is not yet known"
    | _ -> refuse_projection e token "it is not applied to a visible argument"
  in
  let record = visible ctx expected in
  match
    List.find_opt
      (function
        | Session.Global { id; _ } -> (
            match Session.Ids.find_opt e.session.fields id with
            | Some (found, _) -> found = record
            | None -> false)
        | _ -> false)
      candidates
  with
  | Some candidate -> candidate
  | None -> refuse_projection e token "no matching candidate found"
