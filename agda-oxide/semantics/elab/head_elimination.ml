(* The type of a constructor after its parameters, and the arguments that
   are left for its fields. Parameters are not stored in constructor terms,
   but they are the first hidden arguments a constructor takes: one that is
   written is checked, the others are those of the expected type when it is
   [known], and metavariables otherwise. [check] checks an argument. *)
let constructor_fields ~check ?(fixed = 0) e ctx id known
    (arguments : Operators.argument list) =
  let constructor = Session.constructor_of e id in
  (* The parameters of the modules still open here come from the context,
     and the written arguments start after them. *)
  let shared = Session.shared_parameters e ctx constructor.Core.datatype in
  let rec go slot type_ count known (arguments : Operators.argument list) =
    if count = 0 then (type_, arguments)
    else
      match Core.force e.Session.core type_ with
      | Core.VPi (_, _, closure) when slot < shared ->
          let value, known =
            match known with
            | value :: known -> (value, known)
            | [] -> (Context.slot_value e.Session.core ctx slot, [])
          in
          go (slot + 1)
            (Core.instantiate e.core closure value)
            (count - 1) known arguments
      | Core.VPi (binder, domain, closure) ->
          let given, arguments =
            match arguments with
            | ({ Operators.arg_visibility; Operators.arg_name; _ } as argument)
              :: rest
              when slot >= fixed
                   && arg_visibility = binder.Core.visibility
                   &&
                   match arg_name with
                   | None -> true
                   | Some name -> String.equal name binder.name ->
                (Some argument, rest)
            | _ -> (None, arguments)
          in
          let expected, known =
            match known with
            | value :: known -> (Some value, known)
            | [] -> (None, [])
          in
          let value =
            match (given, expected) with
            | Some argument, _ ->
                let value = Session.eval e ctx (check e ctx argument domain) in
                Option.iter
                  (Session.unify e ctx
                     (Operators.tree_token e argument.Operators.arg_tree)
                     value)
                  expected;
                value
            | None, Some value -> value
            | None, None when binder.visibility = Core.Instance ->
                Session.eval e ctx
                  (Instances.resolve_binder e ctx (Core.origin e.core) binder
                     domain)
            | None, None ->
                Session.eval e ctx
                  (Metas.typed_meta e ctx (Core.origin e.core) domain)
          in
          go (slot + 1)
            (Core.instantiate e.core closure value)
            (count - 1) known arguments
      | _ -> raise (Core.Internal "constructor parameter telescope")
  in
  go 0 (Core.global e.core id).Core.type_value constructor.parameters known
    arguments

let insert_instance e ctx token term (binder : Core.binder) domain closure =
  let evidence = Instances.resolve_binder e ctx token binder domain in
  let argument =
    if binder.Core.irrelevant then Core.App (Core.Def Core.erased, evidence)
    else evidence
  in
  let value = Session.eval e ctx argument in
  (Core.App (term, argument), Core.instantiate e.Session.core closure value)

(* Apply a term to metavariables and instance solutions for the hidden
   arguments it still takes. *)
let rec insert_hidden ~delay_erased e ctx pending term type_ =
  match Core.force e.Session.core type_ with
  | Core.VPi (binder, domain, closure)
    when binder.Core.visibility = Core.Implicit && binder.irrelevant ->
      let evidence =
        Metas.irrelevant_meta e ctx (Core.origin e.core) ~erased:binder.erased
          domain
      in
      insert_hidden ~delay_erased e ctx pending
        (Core.App (term, evidence))
        (Core.instantiate e.core closure (Session.eval e ctx evidence))
  | Core.VPi (binder, domain, closure)
    when binder.Core.visibility = Core.Implicit ->
      let meta =
        Metas.omitted_meta e ctx (Core.origin e.core) binder closure domain
      in
      insert_hidden ~delay_erased e ctx pending
        (Core.App (term, meta))
        (Core.instantiate e.core closure (Session.eval e ctx meta))
  | Core.VPi (binder, domain, closure)
    when delay_erased
         && binder.Core.visibility = Core.Instance
         && binder.irrelevant ->
      let token = Core.origin e.core in
      let evidence = Instances.irrelevant_evidence e ctx token in
      let argument = Core.App (Core.Def Core.erased, evidence) in
      insert_hidden ~delay_erased e ctx
        ((token, binder, domain, evidence) :: pending)
        (Core.App (term, argument))
        (Core.instantiate e.core closure (Session.eval e ctx argument))
  | Core.VPi (binder, domain, closure)
    when binder.Core.visibility = Core.Instance ->
      let term, type_ =
        insert_instance e ctx (Core.origin e.core) term binder domain closure
      in
      insert_hidden ~delay_erased e ctx pending term type_
  | reduced ->
      (* A projected function may still take hidden arguments. Retain its
         final family call for checking, even if the last force exposed a
         blocked head. Inference consumes just the reduced type. *)
      #(term, reduced, type_, pending)

let insert_implicit e ctx term type_ =
  let #(term, type_, _, _) =
    insert_hidden ~delay_erased:false e ctx [] term type_
  in
  (term, type_)

(* The parameters that the module application which copied [id], written at
   [token], fixes: those of its copy of the constructor's datatype. The copy
   still takes the parameters of the module that holds it, under that
   module's names, as Agda's copy of the constructor does. Hidden
   [arguments] written for them are checked by [check] in order, and the
   others are returned. *)
let written_parameters ?check e ctx token id
    (arguments : Operators.argument list) =
  match Hashtbl.find_opt e.Session.fixed_constructors token with
  | None -> ([], arguments)
  | Some uses -> (
      match List.find_opt (fun use -> use.Session.constructor = id) uses with
      | Some
          {
            Session.fixed =
              Some (Session.Global { id = copy; prefix; parameters; _ });
            _;
          } -> (
          (* Only the module parameters the copy still takes are inserted,
             not the indices of the datatype it stands for. *)
          let term, type_ = Head_names.global_reference e ctx copy prefix in
          let rec insert count term type_ (arguments : Operators.argument list)
              =
            if count = 0 then (term, arguments)
            else
              match Core.force e.core type_ with
              | Core.VPi (binder, domain, closure) ->
                  let argument, arguments =
                    match (check, arguments) with
                    | ( Some check,
                        ({
                           Operators.arg_visibility = Core.Implicit;
                           Operators.arg_name;
                           _;
                         } as argument)
                        :: rest )
                      when match arg_name with
                           | None -> true
                           | Some name -> String.equal name binder.Core.name ->
                        (check e ctx argument domain, rest)
                    | _ ->
                        ( Metas.omitted_meta e ctx (Core.origin e.core) binder
                            closure domain,
                          arguments )
                  in
                  insert (count - 1)
                    (Core.App (term, argument))
                    (Core.instantiate e.core closure
                       (Session.eval e ctx argument))
                    arguments
              | _ -> (term, arguments)
          in
          let term, arguments = insert parameters term type_ arguments in
          match Core.force e.core (Session.eval e ctx term) with
          | Core.VDef (_, spine) ->
              (Session.arguments_of_spine e spine, arguments)
          | _ -> raise (Core.Internal "copied datatype"))
      | _ -> ([], arguments))

let fixed_parameters e ctx token id = fst (written_parameters e ctx token id [])

(* What a copied constructor in a pattern fixes. Agda's [checkParameters]
   compares the parameters only when the copy of the datatype reduces
   without arguments: when it takes none of its module's parameters. *)
let pattern_parameters e ctx token id =
  match Hashtbl.find_opt e.Session.fixed_constructors token with
  | Some uses
    when List.exists
           (fun use ->
             match use with
             | {
              Session.constructor;
              Session.fixed = Some (Session.Global { parameters; _ });
             } ->
                 constructor = id && parameters > 0
             | _ -> false)
           uses ->
      []
  | _ -> fixed_parameters e ctx token id

(* A copied constructor's fixed parameters must be those of the type it is
   used at. *)
let check_fixed_parameters e ctx token fixed expected =
  let rec go fixed expected =
    match (fixed, expected) with
    | value :: fixed, other :: expected ->
        Session.unify e ctx token value other;
        go fixed expected
    | _ -> ()
  in
  go fixed expected

(* A local pattern lambda can be waiting on the family of a record.
   A law such as [(x : M) → op x unit ≡ x] first fixes that family through
   its domain. Check the operation before solving it from a single input.
   The whole function comparison still runs below. *)
let settle_law e ctx token inferred expected =
  match (Core.force e.Session.core inferred, Core.force e.core expected) with
  | Core.VPi (given, source, _), Core.VPi (wanted, target, body)
    when given.Core.visibility = Core.Explicit
         && wanted.Core.visibility = Core.Explicit
         && not
              (given.irrelevant || wanted.irrelevant || given.erased
             || wanted.erased) -> (
      let rec result level body =
        Core.tick e.core;
        match
          Core.force e.core
            (Core.instantiate e.core body (Core.VRigid (level, [])))
        with
        | Core.VPi ({ Core.visibility = Core.Explicit; _ }, _, rest) ->
            result (level + 1) rest
        | other -> Session.path_type e other
      in
      let pending value =
        match Core.force e.core value with
        | Core.VFlex (meta, Core.EApp _ :: _) ->
            List.exists
              (fun obligation ->
                Core.tick e.core;
                obligation.Session.constructor_meta = meta
                &&
                match obligation.constructor_operands with
                | Session.Postponed_lambda
                    { lambda = { form = Parse.Ext_lambda _; _ }; _ } ->
                    true
                | _ -> false)
              e.constructor_obligations
        | _ -> false
      in
      match result ctx.Context.level body with
      | Some (_, _, left, right) when pending left || pending right ->
          Session.unify e ctx token source target;
          ignore (Metas.settle_constructors e)
      | _ -> ())
  | _ -> ()

(* A type family can compute to a projection or stop on an unknown
   index. In lossy mode keep the call on both sides of the comparison
   so that the ordinary trial can check its arguments and its image.
   Always expose function types for implicit insertion. *)
let comparison_family e original reduced =
  match (original, reduced) with
  | Core.VCall _, (Core.VDef _ | Core.VBlocked _ | Core.VRigid _)
    when e.Session.core.call_inference = Core.Lossy ->
      original
  | _ -> reduced

let check_implicit e ctx token term type_ expected =
  let #(term, type_, original, pending) =
    insert_hidden ~delay_erased:true e ctx [] term type_
  in
  if
    e.Session.constructor_obligations <> [] && Options.cubical e.options = `Full
  then settle_law e ctx token type_ expected;
  let type_ = comparison_family e original type_ in
  Sizes.subtype
    ~value:(lazy (Session.eval e ctx term))
    e ctx token type_ expected;
  (match pending with
  | [] -> ()
  | requests ->
      List.iter
        (fun (token, binder, domain, meta) ->
          ignore (Instances.resolve_binder ~meta e ctx token binder domain))
        (List.rev requests));
  term

(* An indexed result can expose its datatype only after computing its
   index. Resolve just the instance blocking that computation, as
   for an indexed function applied to its next argument. *)
let rec force_indexed_type e type_ =
  match Core.force e.Session.core type_ with
  | Core.VBlocked (_, _, blocker)
    when blocker >= 0 && Instances.resolve_blocker e blocker ->
      Core.tick e.core;
      force_indexed_type e type_
  | type_ -> type_

(* [r .π]: the field [π] of a value of a record type. *)
let postfix_projection e ctx token term type_ projection =
  Head_names.erased_use e token projection;
  let name =
    Core.short_name (Core.global e.Session.core projection).Core.name
  in
  (* A projection that belongs to one record tells the type of a value
     whose type is still unknown, as the application of the projection
     function would: [n .force] makes [n] a [Thunk F i]. *)
  let type_ =
    match
      ( force_indexed_type e type_,
        Session.Ids.find_opt e.session.fields projection )
    with
    | Core.VFlex _, Some (record, _) ->
        let info = Option.get (Session.datatype_of e record) in
        (* Parameters bound by an enclosing module are already in scope,
           just as for a prefix application of the projection. *)
        let shared = Session.shared_parameters e ctx record in
        let rec parameters slot record_type arguments =
          if slot = info.Core.parameters then List.rev arguments
          else
            match Core.force e.core record_type with
            | Core.VPi (_, domain, closure) ->
                let argument =
                  if slot < shared then
                    Context.slot_value e.Session.core ctx slot
                  else Session.eval e ctx (Metas.typed_meta e ctx token domain)
                in
                parameters (slot + 1)
                  (Core.instantiate e.core closure argument)
                  (argument :: arguments)
            | _ -> raise (Core.Internal "record parameter telescope")
        in
        let arguments =
          parameters 0 (Core.global e.core record).Core.type_value []
        in
        (* The equation can wait for a later argument to determine a
         dependent family. Use the required record type now and retain
         the equation for the declaration's ordinary retry. *)
        let required = Core.VDef (record, Core.spine_of arguments) in
        Session.unify e ctx token type_ required;
        required
    | _ -> type_
  in
  match
    (Core.force e.core type_, Session.Ids.find_opt e.session.fields projection)
  with
  | Core.VDef (data, spine), Some (record, index) when record = data -> (
      if Session.Ids.mem e.session.irrelevant projection then
        Head_names.irrelevant_projection e token;
      let info = Option.get (Session.datatype_of e data) in
      let parameters =
        Context.take info.Core.parameters (Session.arguments_of_spine e spine)
      in
      (* Evaluating an entire eta constructor in its own clauses would
         re-enter the field being checked. Only select a visible helper
         whose clauses are already installed. *)
      let field =
        let fallback () = Core.Proj (term, index, projection) in
        if e.active_copatterns = [] then fallback ()
        else
          match Core.spine_view [] term with
          | Core.Def id, arguments
            when List.mem id e.active_copatterns
                 && not (Core.global e.core id).Core.sealed -> (
              match Session.Ids.find_opt e.session.copattern_fields id with
              | Some (owner, fields)
                when owner = data && fields.(index) <> Core.erased -> (
                  let auxiliary = fields.(index) in
                  match Core.global e.core auxiliary with
                  | {
                   Core.sealed = false;
                   Core.definition = Core.Function { Core.tree = Some _; _ };
                   _;
                  } ->
                      List.fold_left
                        (fun head arg -> Core.App (head, arg))
                        (Core.Def auxiliary) arguments
                  | _ -> fallback ())
              | _ -> fallback ())
          | _ -> fallback ()
      in
      (* The field itself retains the checked principal. Its type often
         needs only the record parameters, as in [p i .fst]. Computing
         the entire path here can expand a transport before selection. *)
      let principal =
        List.fold_left (Session.instantiate_pi e)
          (Core.global e.core projection).Core.type_value parameters
      in
      match Core.force e.core principal with
      | Core.VPi (_, _, closure) ->
          let argument =
            if
              e.core.operand_capture = None
              && (not (Core.rewriting_active e.core))
              && Core.term_slots 0 closure.Core.body land 1 = 0
            then Core.VDef (Core.erased, [])
            else Session.eval e ctx term
          in
          (field, Core.instantiate e.core closure argument)
      | _ -> raise (Core.Internal "expected a function type"))
  | other, _ ->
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
  | Core.VDef (data, _) when Option.is_some (Session.record_origin e data) ->
      Option.get (Session.record_origin e data)
  | Core.VFlex _ | Core.VBlocked _ ->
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
    match (values, Core.force e.Session.core remaining) with
    | [], Core.VPi ({ Core.visibility = Core.Instance; _ }, domain, _) ->
        Core.convertible e.core ctx.Context.level domain type_
    | value :: rest, Core.VPi (binder, _, closure)
      when binder.Core.visibility <> Core.Explicit ->
        Core.tick e.core;
        takes_instance rest (Core.instantiate e.core closure value)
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
        Core.tick e.core;
        match Core.force e.core type_ with
        | Core.VPi (binder, domain, closure) ->
            let matches =
              binder.Core.visibility = argument.Operators.arg_visibility
              &&
              match argument.arg_name with
              | None -> true
              | Some name -> String.equal name binder.name
            in
            (if matches then
               let supplied =
                 Session.erased_position e binder.erased (fun () ->
                     check e ctx argument domain)
               in
               Session.unify e ctx
                 (Operators.tree_token e argument.arg_tree)
                 (Session.eval e ctx supplied)
                 value);
            parameters
              (Core.instantiate e.core closure value)
              values
              (if matches then rest else written)
        | _ -> raise (Core.Internal "projection telescope"))
  in
  if not (takes_instance values projection_type) then None
  else (
    parameters projection_type values before;
    Some (postfix_projection e ctx token principal type_ origin))

let instance_projection ~check e ctx token chosen projection_type principal
    type_ before =
  match Session.alias_target chosen with
  | Session.Global { id; prefix; _ } -> (
      match Session.Ids.find_opt e.Session.session.field_origins id with
      | Some (origin, position) when position >= prefix -> (
          match Core.force e.core type_ with
          | Core.VDef (_, spine) when position = List.length spine ->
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
    match Core.force e.Session.core (Core.global e.core id).Core.type_value with
    | Core.VPi (_, domain, _) -> (
        match Core.force e.core domain with
        | Core.VDef (data, _) -> Session.record_origin e data = Some record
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
                if scoped = record then Some id else None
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
  | [ (_, candidate) ] -> candidate
  | found ->
      refuse_projection e token
        ("several matching candidates can be applied: "
        ^ String.concat ", "
            (List.rev_map
               (fun (key, _) -> (Core.global e.core key).Core.name)
               found))

(* An overloaded projection without a visible argument is chosen by the
   expected type: its first visible domain must be a record type, and the
   candidate is that record's own field. *)
let projection_for_expected e ctx token candidates expected =
  let rec visible ctx type_ =
    match Core.force e.Session.core type_ with
    | Core.VPi (binder, domain, closure)
      when binder.Core.visibility <> Core.Explicit ->
        let inner = Session.bind e ctx "" binder domain in
        visible inner
          (Core.instantiate e.core closure
             (Core.VRigid (ctx.Context.level, [])))
    | Core.VPi (_, domain, _) -> principal_record e ctx token domain
    | Core.VFlex _ | Core.VBlocked _ ->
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
