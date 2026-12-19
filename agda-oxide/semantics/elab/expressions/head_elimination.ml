(* The type of a constructor after its parameters, and the arguments that
   are left for its fields. Parameters are not stored in constructor terms,
   but they are the first hidden arguments a constructor takes: one that is
   written is checked, the others are those of the expected type when it is
   [known], and metavariables otherwise. [check] checks an argument. *)
let constructor_fields ~check ?(fixed = 0) (e : Session.state) ctx id known
    (arguments : Operators.argument list) =
  let constructor = Session.constructor_of e id in
  (* The parameters of the modules still open here come from the context,
     and the written arguments start after them. *)
  let shared = Session.shared_parameters e ctx constructor.Term.datatype in
  let rec go slot type_ count known (arguments : Operators.argument list) =
    if count = 0 then (type_, arguments)
    else
      match Eval.force e.core type_ with
      | Term.VPi (_, _, closure) when slot < shared ->
          let value, known =
            match known with
            | value :: known -> (value, known)
            | [] -> (Context.slot_value e.core ctx slot, [])
          in
          go (slot + 1)
            (Eval.instantiate e.core closure value)
            (count - 1) known arguments
      | Term.VPi (binder, domain, closure) ->
          let given, arguments =
            match arguments with
            | ({ Operators.arg_visibility; arg_name; _ } as argument) :: rest
              when slot >= fixed
                   && arg_visibility = binder.Term.visibility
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
                let value =
                  Session.erased_position e binder.erased (fun () ->
                      Session.eval e ctx (check e ctx argument domain))
                in
                Option.iter
                  (Session.unify e ctx
                     (Operators.tree_token e argument.Operators.arg_tree)
                     value)
                  expected;
                value
            | None, Some value -> value
            | None, None when binder.visibility = Term.Instance ->
                Session.eval e ctx
                  (Instances.resolve_binder e ctx (Term.origin e.core) binder
                     domain)
            | None, None ->
                Session.eval e ctx
                  (Metas.omitted_meta e ctx (Term.origin e.core) binder closure
                     domain)
          in
          go (slot + 1)
            (Eval.instantiate e.core closure value)
            (count - 1) known arguments
      | _ -> raise (Term.Internal "constructor parameter telescope")
  in
  go 0 (Term.global e.core id).Term.type_value constructor.parameters known
    arguments

let insert_instance e ctx token term (binder : Term.binder) domain closure =
  let evidence = Instances.resolve_binder e ctx token binder domain in
  let argument =
    if binder.Term.irrelevant then Term.App (Term.Def Term.erased, evidence)
    else evidence
  in
  let value = Session.eval e ctx argument in
  (Term.App (term, argument), Eval.instantiate e.Session.core closure value)

(* Apply a term to metavariables and instance solutions for the hidden
   arguments it still takes. *)
let rec insert_hidden ~delay_erased e ctx pending term type_ =
  match Eval.force e.Session.core type_ with
  | Term.VPi (binder, domain, closure)
    when binder.visibility = Term.Implicit && binder.irrelevant ->
      let evidence =
        Metas.irrelevant_meta e ctx (Term.origin e.core) ~erased:binder.erased
          domain
      in
      insert_hidden ~delay_erased e ctx pending
        (Term.App (term, evidence))
        (Eval.instantiate e.core closure (Session.eval e ctx evidence))
  | Term.VPi (binder, domain, closure) when binder.visibility = Term.Implicit ->
      let meta =
        Metas.omitted_meta e ctx (Term.origin e.core) binder closure domain
      in
      insert_hidden ~delay_erased e ctx pending
        (Term.App (term, meta))
        (Eval.instantiate e.core closure (Session.eval e ctx meta))
  | Term.VPi (binder, domain, closure)
    when delay_erased && binder.visibility = Term.Instance && binder.irrelevant
    ->
      let token = Term.origin e.core in
      let evidence = Instances.irrelevant_evidence e ctx token in
      let argument = Term.App (Term.Def Term.erased, evidence) in
      insert_hidden ~delay_erased e ctx
        ((token, binder, domain, evidence) :: pending)
        (Term.App (term, argument))
        (Eval.instantiate e.core closure (Session.eval e ctx argument))
  | Term.VPi (binder, domain, closure) when binder.visibility = Term.Instance ->
      let term, type_ =
        insert_instance e ctx (Term.origin e.core) term binder domain closure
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

(* A copied constructor still takes its enclosing module's parameters.
   Check written arguments in order and search for omitted instances. *)
let written_parameters ?check e ctx token id
    (arguments : Operators.argument list) =
  let module Names = Head_names in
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
          let term, type_ = Names.global_reference e ctx copy prefix in
          let rec insert count term type_ (arguments : Operators.argument list)
              =
            if count = 0 then (term, arguments)
            else
              match Eval.force e.core type_ with
              | Term.VPi (binder, domain, closure) ->
                  let argument, arguments =
                    match (check, arguments) with
                    | Some check, argument :: rest
                      when (argument.arg_visibility
                           =
                           if binder.visibility = Term.Instance then
                             Term.Instance
                           else Term.Implicit)
                           && Option.fold ~none:true
                                ~some:(String.equal binder.name)
                                argument.arg_name ->
                        (check e ctx argument domain, rest)
                    | _ when binder.visibility = Term.Instance ->
                        ( Instances.resolve_binder e ctx (Term.origin e.core)
                            binder domain,
                          arguments )
                    | _ ->
                        ( Metas.omitted_meta e ctx (Term.origin e.core) binder
                            closure domain,
                          arguments )
                  in
                  insert (count - 1)
                    (Term.App (term, argument))
                    (Eval.instantiate e.core closure
                       (Session.eval e ctx argument))
                    arguments
              | _ -> (term, arguments)
          in
          let term, arguments = insert parameters term type_ arguments in
          match Eval.force e.core (Session.eval e ctx term) with
          | Term.VDef (_, spine) ->
              (Session.arguments_of_spine e spine, arguments)
          | _ -> raise (Term.Internal "copied datatype"))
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
              fixed = Some (Session.Global { parameters; _ });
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
  match (Eval.force e.Session.core inferred, Eval.force e.core expected) with
  | Term.VPi (given, source, _), Term.VPi (wanted, target, body)
    when given.Term.visibility = Term.Explicit
         && wanted.Term.visibility = Term.Explicit
         && not
              (given.irrelevant || wanted.irrelevant || given.erased
             || wanted.erased) -> (
      let rec result level body =
        Term.tick e.core;
        match
          Eval.force e.core
            (Eval.instantiate e.core body (Term.VRigid (level, [])))
        with
        | Term.VPi ({ Term.visibility = Term.Explicit; _ }, _, rest) ->
            result (level + 1) rest
        | other -> Session.path_type e other
      in
      let pending value =
        match Eval.force e.core value with
        | Term.VFlex (meta, Term.EApp _ :: _) ->
            List.exists
              (fun obligation ->
                Term.tick e.core;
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

(* In lossy mode keep the family call for the argument and image trial,
   even when its index reduces it to an explicit function. Expose hidden
   binders for implicit insertion. *)
let comparison_family e original reduced =
  match (original, reduced) with
  | Term.VCall _, Term.VPi ({ visibility = Term.Explicit; _ }, _, _)
  | Term.VCall _, (Term.VDef _ | Term.VBlocked _ | Term.VRigid _)
    when e.Session.core.call_inference = Term.Lossy ->
      original
  | _ -> reduced

(* PartialP φ A computes to .(p : IsOne φ) → A p. Infer the
   family before comparison on the irrelevant argument loses its head.
   The complete function type is still checked below. *)
let settle_partial_family e ctx inferred expected =
  let core = e.Session.core in
  let family = function
    | Term.VPi
        ( {
            Term.visibility = Term.Explicit;
            irrelevant = true;
            erased = false;
            _;
          },
          domain,
          {
            Term.body =
              Term.App (Term.Var 1, Term.App (Term.Def erased, Term.Var 0));
            env = fn :: _;
          } )
      when erased = Term.erased -> (
        match Eval.force core domain with
        | Term.VDef (id, [ Term.EApp _ ]) when id = core.faces.is_one ->
            Some (domain, Eval.force core (Eval.force_operand core fn))
        | _ -> None)
    | _ -> None
  in
  match family inferred with
  | Some (domain, (Term.VFlex _ as meta)) -> (
      match family (Eval.force core expected) with
      | Some (target, (Term.VRigid (_, []) as known))
        when Unify.convertible core ctx.Context.level domain target ->
          ignore (Unify.try_equate core ctx.level meta known)
      | _ -> ())
  | _ -> ()

(* In [P (compose f ?g)] the nested call can project the result of
   [?g] while comparing the two function types. Only look through the
   retained arguments. Never force a call just to find a candidate. *)
let settle_composed_function e token original reduced =
  let last = function
    | Term.VCall (_, Term.EApp argument :: _, _) ->
        This argument.Term.operand_raw
    | _ -> Null
  in
  match reduced with
  | Term.VPi _
    when e.Session.core.call_inference = Term.Lossy
         && e.core.operand_capture = None
         && not (Eval.rewriting_active e.core) -> (
      match last original with
      | This call -> (
          match last call with
          | This (Term.VFlex (meta, _)) ->
              Metas.expand_applied_function e token meta
          | _ -> ())
      | Null -> ())
  | _ -> ()

let check_implicit e ctx token term type_ expected =
  let #(term, type_, original, pending) =
    insert_hidden ~delay_erased:true e ctx [] term type_
  in
  if
    e.Session.constructor_obligations <> [] && Options.cubical e.options = `Full
  then settle_law e ctx token type_ expected;
  if Options.cubical e.options <> `None then
    settle_partial_family e ctx type_ expected;
  settle_composed_function e token original type_;
  Metas.settle_path_instances e type_ expected;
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
  match Eval.force e.Session.core type_ with
  | Term.VBlocked (_, _, blocker)
    when blocker >= 0 && Instances.resolve_blocker e blocker ->
      Term.tick e.core;
      force_indexed_type e type_
  | type_ -> type_

(* [r .π]: the field [π] of a value of a record type. *)
let postfix_projection ?(supplied = false) (e : Session.state) ctx token term
    type_ projection =
  let module Names = Head_names in
  Names.erased_use e token projection;
  let name = Term.short_name (Term.global e.core projection).Term.name in
  (* A projection that belongs to one record tells the type of a value
     whose type is still unknown, as the application of the projection
     function would: [n .force] makes [n] a [Thunk F i]. *)
  let type_ =
    match
      ( force_indexed_type e type_,
        Session.Ids.find_opt e.session.fields projection )
    with
    | Term.VFlex _, Some (record, _) ->
        let info = Option.get (Session.datatype_of e record) in
        (* Parameters bound by an enclosing module are already in scope,
           just as for a prefix application of the projection. *)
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
        let arguments =
          parameters 0 (Term.global e.core record).Term.type_value []
        in
        (* The equation can wait for a later argument to determine a
         dependent family. Use the required record type now and retain
         the equation for the declaration's ordinary retry. *)
        let required = Term.VDef (record, Term.spine_of arguments) in
        Session.unify e ctx token type_ required;
        required
    | _ -> type_
  in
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
      (* Evaluating an entire eta constructor in its own clauses would
         re-enter the field being checked. Only select a visible helper
         whose clauses are already installed. *)
      let field =
        let fallback () = Term.Proj (term, index, projection) in
        if e.active_copatterns = [] then fallback ()
        else
          match Term.spine_view [] term with
          | Term.Def id, arguments
            when List.mem id e.active_copatterns
                 && not (Term.global e.core id).Term.sealed -> (
              match Session.Ids.find_opt e.session.copattern_fields id with
              | Some (owner, fields)
                when owner = data && fields.(index) <> Term.erased -> (
                  let auxiliary = fields.(index) in
                  match Term.global e.core auxiliary with
                  | {
                   Term.sealed = false;
                   definition = Term.Function { Term.tree = Some _; _ };
                   _;
                  } ->
                      List.fold_left
                        (fun head arg -> Term.App (head, arg))
                        (Term.Def auxiliary) arguments
                  | _ -> fallback ())
              | _ -> fallback ())
          | _ -> fallback ()
      in
      (* The field itself retains the checked principal. Its type often
         needs only the record parameters, as in [p i .fst]. Computing
         the entire path here can expand a transport before selection. *)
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
