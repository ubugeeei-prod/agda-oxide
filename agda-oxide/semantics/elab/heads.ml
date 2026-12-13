open Core
open Context
open Session
open Operators
open Metas

type head =
  | Head_term of term * value
  | Head_constructors of int list * int
  | Head_sort of universe
  | Head_synonym of synonym * int
  | Head_projections of entity list

let global_reference = Session.global_reference

(* Upstream refuses to form a sort in Prop without the option, even when
   Agda.Primitive brings the name into scope. *)
let require_prop e token =
  if not (Options.prop e.options) then
    fail e token "Prop is disabled: it needs the --prop option"

(* A variable whose type is in Prop is irrelevant, but every position that
   accepts it is in Prop too: whatever is built from it is a proof. *)
let relevant_use ?parameter e ctx token index =
  let binder : binder = List.nth ctx.binders index in
  let name () =
    let name = List.nth ctx.names index in
    if name <> "" then name
    else match parameter with Some name -> name | None -> text e token
  in
  if
    e.erasing = 0 && binder.irrelevant
    && not (proposition e ctx (List.nth ctx.types index))
  then
    fail e token
      (Printf.sprintf
         "%s is irrelevant, so it cannot be used in a relevant position"
         (name ()))
  else if e.compile_time = 0 && binder.erased then
    fail e token
      (Printf.sprintf
         "[VariableIsErased] Variable %s is declared erased, so it cannot be \
          used here"
         (name ()))

(* Agda's [DefinitionIsErased]: an erased definition, constructor, or
   projection is usable only in compile-time mode. *)
let fail_erased_use ?last e token =
  let name =
    match last with
    | Some last ->
        Parse.name_text e.tokens { first = token; last; form = Parse.Ident }
    | None -> text e token
  in
  fail e token
    (Printf.sprintf
       "[DefinitionIsErased] Identifier %s is declared erased, so it cannot be \
        used here"
       name)

let erased_use ?last e token id =
  (* The same checked Glue interface can be imported by both cubical
     modes. Its primitives are erased only in the erased consumer. *)
  if
    e.compile_time = 0
    && (Ids.mem e.session.erased id
       || Options.cubical e.options = `Erased
          &&
          match (Core.global e.core id).definition with
          | Primitive (Kan ((Glue_type _ | Glue _ | Unglue _), _)) -> true
          | _ -> false)
  then fail_erased_use ?last e token

let check_alias_use ?last e token = function
  | Erased_alias _ when e.compile_time = 0 -> fail_erased_use ?last e token
  | _ -> ()

(* The global that [quote name] denotes, as Agda's [quote] resolves it: a
   defined name or an unambiguous constructor, never a bound variable. *)
let rec quoted_name e ctx (name : Parse.expr) =
  match name.form with
  | Parse.Paren inner -> quoted_name e ctx inner
  | Parse.Ident -> (
      let variable () =
        fail e name.first
          ("quote: " ^ text e name.first ^ " is a variable, not a defined name")
      in
      if name.first = name.last && lookup ctx (text e name.first) >= 0 then
        variable ();
      match find_entry e name with
      | Some entry -> (
          match entry_names entry with
          | [ quoted ] ->
              let id = Core.name_target quoted in
              if Ids.mem e.session.let_values id then variable ();
              warn_named_use e name.first id;
              quoted
          | [] -> (
              match entry.entity with
              | Ambiguous candidates -> ambiguous e name.first candidates
              | _ -> fail e name.first "quote needs a defined name")
          | _ -> fail e name.first ("quote: ambiguous name " ^ text e name.last)
          )
      | None -> fail e name.first ("not in scope: " ^ text e name.last))
  | _ -> fail e name.first "quote needs a defined name"

let name_literal e ctx token name =
  match builtin e "QNAME" with
  | Some type_ -> (Name (quoted_name e ctx name), VDef (type_, []))
  | None ->
      fail e token "quote needs the QNAME builtin (Agda.Builtin.Reflection)"

let head_of_local e ctx token index =
  relevant_use e ctx token index;
  Head_term (Var index, List.nth ctx.types index)

(* Check the option at the use site, including for imported records. The
   enabled projection is itself an irrelevant definition. *)
let irrelevant_projection e token =
  if not (Options.irrelevant_projections e.options) then
    fail e token
      "the projection of an irrelevant field cannot be used: match on the \
       record's constructor instead";
  if e.erasing = 0 && not e.irrelevant_body then
    fail e token
      ("[DefinitionIsIrrelevant] " ^ text e token
     ^ " is declared irrelevant, so it cannot be used here")

(* The macro that [atom] names, if it names one that no variable hides. *)
let macro_entity e ctx (atom : Parse.expr) =
  match atom.form with
  | Parse.Ident
    when atom.first <> atom.last || lookup ctx (text e atom.first) < 0 -> (
      match find_entity e atom with
      | Some (Global { id; _ } as entity) when Ids.mem e.session.macros id ->
          Some entity
      | _ -> None)
  | _ -> None

(* Where a constructor that a module application copies is written, the
   copies it can stand for. Agda rejects two copies of one constructor
   ([CantResolveOverloadedConstructorsTargetingSameDatatype]). *)
let remember_fixed_constructors e token uses =
  if List.exists (fun use -> use.fixed <> None) uses then (
    let rec repeated = function
      | [] -> false
      | use :: rest ->
          List.exists (fun other -> other.constructor = use.constructor) rest
          || repeated rest
    in
    if repeated uses then
      fail e token
        "cannot resolve overloaded constructors targeting the same datatype";
    Hashtbl.replace e.fixed_constructors token uses)

let rec head_of_entity ?last e ctx token = function
  | Erased_alias original as alias ->
      check_alias_use ?last e token alias;
      head_of_entity ?last e ctx token original
  | Global { id; prefix; _ } ->
      erased_use ?last e token id;
      if Ids.mem e.session.irrelevant id then
        if Ids.mem e.session.field_names id then irrelevant_projection e token
        else if e.erasing = 0 && not e.irrelevant_body then
          fail e token
            (Printf.sprintf
               "%s is declared irrelevant, so it cannot be used here"
               (text e token));
      let term, type_ = global_reference e ctx id prefix in
      Head_term (term, type_)
  | Constructors uses -> (
      (* The constructors of an abstract datatype are not in scope outside
         the abstract definitions that see it. *)
      let hidden { constructor; _ } =
        (Core.global e.core (constructor_of e constructor).datatype).sealed
      in
      let visible = List.filter (fun use -> not (hidden use)) uses in
      List.iter (fun use -> erased_use ?last e token use.constructor) visible;
      match visible with
      | [] ->
          fail e token
            (Printf.sprintf
               "Constructor %s is abstract, thus, not in scope here"
               (text e token))
      | visible ->
          remember_fixed_constructors e token visible;
          Head_constructors (constructor_ids visible, token))
  | Sort_name universe -> Head_sort universe
  | Generalizable index -> (
      match e.generalizing with
      | Some _ ->
          if
            e.session.generalizables.(index).variable_binder.irrelevant
            && e.erasing = 0 && not e.irrelevant_body
          then
            fail e token
              ("[DefinitionIsIrrelevant] " ^ text e token
             ^ " is declared irrelevant, so it cannot be used here");
          let meta, type_ = e.hooks.generalize e index in
          Head_term (quote e ctx meta, type_)
      | None ->
          fail e token
            "a generalizable variable can only be used in a type signature")
  | Notation _ ->
      fail e token "a notation can only be used with all of its parts"
  | Synonym candidates ->
      Head_synonym (Synonyms.resolve e token candidates, token)
  | Ambiguous candidates as entity -> (
      match field_candidates e entity with
      | Some candidates -> Head_projections candidates
      | None -> ambiguous e token candidates)

let head_of_use ?last e ctx token entity =
  warn_entity_use e token entity;
  head_of_entity ?last e ctx token entity

let require_two_level e token =
  if not (Options.two_level e.options) then
    fail e token
      "Universe SSet is disabled (use option --two-level to enable SSet)"

let fixed_sort e token universe level =
  if level > max_sort_suffix then
    unsupported e token ("universe level above " ^ string_of_int max_sort_suffix);
  match universe with
  | Set_name ->
      Head_term
        ( Sort (Universe (closed_level_term level)),
          VSort (VUniverse (closed_level (level + 1))) )
  | Prop_name ->
      require_prop e token;
      Head_term
        ( Sort (Proposition (closed_level_term level)),
          VSort (VUniverse (closed_level (level + 1))) )
  | Omega_name -> Head_term (Sort (Omega level), VSort (VOmega (level + 1)))
  | Prop_omega_name ->
      require_prop e token;
      Head_term (Sort (Proposition_omega level), VSort (VOmega (level + 1)))
  | Strict_name ->
      require_two_level e token;
      Head_term
        ( Sort (Strict (closed_level_term level)),
          VSort (VStrict (closed_level (level + 1))) )
  | Strict_omega_name ->
      require_two_level e token;
      Head_term (Sort (Strict_omega level), VSort (VStrict_omega (level + 1)))
  | Level_universe_name | Interval_universe_name ->
      raise (Internal "suffix on a special sort")

let scoped_head ?last e ctx scope token name =
  let exact = Scope.find scope name in
  match suffixed_sort scope name with
  | None -> (
      match exact with
      | Some entry ->
          Some (head_of_use ?last e ctx token (selected_infix e token entry))
      | None -> None)
  | Some (Suffixed_sort (universe, level)) when Option.is_none exact ->
      Some (fixed_sort e token universe level)
  | Some _ -> fail e token ("ambiguous name: " ^ name)

let head_of_name e ctx token name =
  let index = lookup ctx name in
  if index >= 0 then head_of_local e ctx token index
  else
    match scoped_head e ctx e.scope token name with
    | Some head -> head
    | None -> fail e token ("not in scope: " ^ name)

let head_of_atom e ctx (atom : Parse.expr) =
  match atom.form with
  | Parse.Ident when atom.first = atom.last ->
      Some (head_of_name e ctx atom.first (text e atom.first))
  | Parse.Ident -> (
      let head =
        match qualifier e atom with
        | Some scope ->
            scoped_head ~last:atom.last e ctx scope atom.first
              (text e atom.last)
        | None -> None
      in
      match head with
      | Some _ -> head
      | None ->
          fail e atom.first ("not in scope: " ^ Parse.name_text e.tokens atom))
  | _ -> None

(* The type of a constructor after its parameters, and the arguments that
   are left for its fields. Parameters are not stored in constructor terms,
   but they are the first hidden arguments a constructor takes: one that is
   written is checked, the others are those of the expected type when it is
   [known], and metavariables otherwise. [check] checks an argument. *)
let constructor_fields ~check ?(fixed = 0) e ctx id known
    (arguments : argument list) =
  let constructor = constructor_of e id in
  (* The parameters of the modules still open here come from the context,
     and the written arguments start after them. *)
  let shared = shared_parameters e ctx constructor.datatype in
  let rec go slot type_ count known (arguments : argument list) =
    if count = 0 then (type_, arguments)
    else
      match Core.force e.core type_ with
      | VPi (_, _, closure) when slot < shared ->
          let value, known =
            match known with
            | value :: known -> (value, known)
            | [] -> (slot_value ctx slot, [])
          in
          go (slot + 1)
            (Core.instantiate e.core closure value)
            (count - 1) known arguments
      | VPi (binder, domain, closure) ->
          let given, arguments =
            match arguments with
            | ({ arg_visibility; arg_name; _ } as argument) :: rest
              when slot >= fixed
                   && arg_visibility = binder.visibility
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
                let value = eval e ctx (check e ctx argument domain) in
                Option.iter
                  (unify e ctx (tree_token e argument.arg_tree) value)
                  expected;
                value
            | None, Some value -> value
            | None, None when binder.visibility = Instance ->
                eval e ctx
                  (Instances.resolve_binder e ctx (Core.origin e.core) binder
                     domain)
            | None, None ->
                eval e ctx (typed_meta e ctx (Core.origin e.core) domain)
          in
          go (slot + 1)
            (Core.instantiate e.core closure value)
            (count - 1) known arguments
      | _ -> raise (Internal "constructor parameter telescope")
  in
  go 0 (Core.global e.core id).type_value constructor.parameters known arguments

let insert_instance e ctx token term (binder : binder) domain closure =
  let evidence = Instances.resolve_binder e ctx token binder domain in
  let argument =
    if binder.irrelevant then App (Def Core.erased, evidence) else evidence
  in
  let value = eval e ctx argument in
  (App (term, argument), Core.instantiate e.core closure value)

(* Apply a term to metavariables and instance solutions for the hidden
   arguments it still takes. *)
let rec insert_hidden ~delay_erased e ctx pending term type_ =
  match Core.force e.core type_ with
  | VPi (binder, domain, closure)
    when binder.visibility = Implicit && binder.irrelevant ->
      let evidence =
        irrelevant_meta e ctx (Core.origin e.core) ~erased:binder.erased domain
      in
      insert_hidden ~delay_erased e ctx pending
        (App (term, evidence))
        (Core.instantiate e.core closure (eval e ctx evidence))
  | VPi (binder, domain, closure) when binder.visibility = Implicit ->
      let meta =
        omitted_meta e ctx (Core.origin e.core) binder closure domain
      in
      insert_hidden ~delay_erased e ctx pending
        (App (term, meta))
        (Core.instantiate e.core closure (eval e ctx meta))
  | VPi (binder, domain, closure)
    when delay_erased && binder.visibility = Instance && binder.irrelevant ->
      let token = Core.origin e.core in
      let evidence = Instances.irrelevant_evidence e ctx token in
      let argument = App (Def Core.erased, evidence) in
      insert_hidden ~delay_erased e ctx
        ((token, binder, domain, evidence) :: pending)
        (App (term, argument))
        (Core.instantiate e.core closure (eval e ctx argument))
  | VPi (binder, domain, closure) when binder.visibility = Instance ->
      let term, type_ =
        insert_instance e ctx (Core.origin e.core) term binder domain closure
      in
      insert_hidden ~delay_erased e ctx pending term type_
  | type_ -> #(term, type_, pending)

let insert_implicit e ctx term type_ =
  let #(term, type_, _) =
    insert_hidden ~delay_erased:false e ctx [] term type_
  in
  (term, type_)

(* The parameters that the module application which copied [id], written at
   [token], fixes: those of its copy of the constructor's datatype. The copy
   still takes the parameters of the module that holds it, under that
   module's names, as Agda's copy of the constructor does. Hidden
   [arguments] written for them are checked by [check] in order, and the
   others are returned. *)
let written_parameters ?check e ctx token id (arguments : argument list) =
  match Hashtbl.find_opt e.fixed_constructors token with
  | None -> ([], arguments)
  | Some uses -> (
      match List.find_opt (fun use -> use.constructor = id) uses with
      | Some { fixed = Some (Global { id = copy; prefix; parameters; _ }); _ }
        -> (
          (* Only the module parameters the copy still takes are inserted,
             not the indices of the datatype it stands for. *)
          let term, type_ = global_reference e ctx copy prefix in
          let rec insert count term type_ (arguments : argument list) =
            if count = 0 then (term, arguments)
            else
              match Core.force e.core type_ with
              | VPi (binder, domain, closure) ->
                  let argument, arguments =
                    match (check, arguments) with
                    | ( Some check,
                        ({ arg_visibility = Implicit; arg_name; _ } as argument)
                        :: rest )
                      when match arg_name with
                           | None -> true
                           | Some name -> String.equal name binder.name ->
                        (check e ctx argument domain, rest)
                    | _ ->
                        ( omitted_meta e ctx (Core.origin e.core) binder closure
                            domain,
                          arguments )
                  in
                  insert (count - 1)
                    (App (term, argument))
                    (Core.instantiate e.core closure (eval e ctx argument))
                    arguments
              | _ -> (term, arguments)
          in
          let term, arguments = insert parameters term type_ arguments in
          match Core.force e.core (eval e ctx term) with
          | VDef (_, spine) -> (arguments_of_spine spine, arguments)
          | _ -> raise (Internal "copied datatype"))
      | _ -> ([], arguments))

let fixed_parameters e ctx token id = fst (written_parameters e ctx token id [])

(* What a copied constructor in a pattern fixes. Agda's [checkParameters]
   compares the parameters only when the copy of the datatype reduces
   without arguments: when it takes none of its module's parameters. *)
let pattern_parameters e ctx token id =
  match Hashtbl.find_opt e.fixed_constructors token with
  | Some uses
    when List.exists
           (fun use ->
             match use with
             | { constructor; fixed = Some (Global { parameters; _ }) } ->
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
        unify e ctx token value other;
        go fixed expected
    | _ -> ()
  in
  go fixed expected

(* A local pattern lambda can be waiting on the family of a record.
   A law such as [(x : M) → op x unit ≡ x] first fixes that family through
   its domain. Check the operation before solving it from a single input.
   The whole function comparison still runs below. *)
let settle_law e ctx token inferred expected =
  match (Core.force e.core inferred, Core.force e.core expected) with
  | VPi (given, source, _), VPi (wanted, target, body)
    when given.visibility = Explicit
         && wanted.visibility = Explicit
         && not
              (given.irrelevant || wanted.irrelevant || given.erased
             || wanted.erased) -> (
      let rec result level body =
        Core.tick e.core;
        match
          Core.force e.core (Core.instantiate e.core body (VRigid (level, [])))
        with
        | VPi ({ visibility = Explicit; _ }, _, rest) -> result (level + 1) rest
        | other -> path_type e other
      in
      let pending value =
        match Core.force e.core value with
        | VFlex (meta, EApp _ :: _) ->
            List.exists
              (fun obligation ->
                Core.tick e.core;
                obligation.constructor_meta = meta
                &&
                match obligation.constructor_operands with
                | Postponed_lambda
                    { lambda = { form = Parse.Ext_lambda _; _ }; _ } ->
                    true
                | _ -> false)
              e.constructor_obligations
        | _ -> false
      in
      match result ctx.level body with
      | Some (_, _, left, right) when pending left || pending right ->
          unify e ctx token source target;
          ignore (settle_constructors e)
      | _ -> ())
  | _ -> ()

(* A type family can compute to a projection or stop on an unknown
   index. In lossy mode keep the call on both sides of the comparison
   so that the ordinary trial can check its arguments and its image.
   Always expose function types for implicit insertion. *)
let comparison_family e original reduced =
  match (original, reduced) with
  | VCall _, (VDef _ | VBlocked _ | VRigid _) when e.core.call_inference = Lossy
    ->
      original
  | _ -> reduced

let check_implicit e ctx token term type_ expected =
  let #(term, type_, pending) =
    insert_hidden ~delay_erased:true e ctx [] term type_
  in
  if e.constructor_obligations <> [] && Options.cubical e.options = `Full then
    settle_law e ctx token type_ expected;
  Sizes.subtype ~value:(lazy (eval e ctx term)) e ctx token type_ expected;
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
  match Core.force e.core type_ with
  | VBlocked (_, _, blocker)
    when blocker >= 0 && Instances.resolve_blocker e blocker ->
      Core.tick e.core;
      force_indexed_type e type_
  | type_ -> type_

(* [r .π]: the field [π] of a value of a record type. *)
let postfix_projection e ctx token term type_ projection =
  erased_use e token projection;
  let name = Core.short_name (Core.global e.core projection).name in
  (* A projection that belongs to one record tells the type of a value
     whose type is still unknown, as the application of the projection
     function would: [n .force] makes [n] a [Thunk F i]. *)
  let type_ =
    match
      (force_indexed_type e type_, Ids.find_opt e.session.fields projection)
    with
    | VFlex _, Some (record, _) ->
        let info = Option.get (datatype_of e record) in
        (* Parameters bound by an enclosing module are already in scope,
           just as for a prefix application of the projection. *)
        let shared = shared_parameters e ctx record in
        let rec parameters slot record_type arguments =
          if slot = info.parameters then List.rev arguments
          else
            match Core.force e.core record_type with
            | VPi (_, domain, closure) ->
                let argument =
                  if slot < shared then slot_value ctx slot
                  else eval e ctx (typed_meta e ctx token domain)
                in
                parameters (slot + 1)
                  (Core.instantiate e.core closure argument)
                  (argument :: arguments)
            | _ -> raise (Internal "record parameter telescope")
        in
        let arguments =
          parameters 0 (Core.global e.core record).type_value []
        in
        (* The equation can wait for a later argument to determine a
         dependent family. Use the required record type now and retain
         the equation for the declaration's ordinary retry. *)
        let required = VDef (record, spine_of arguments) in
        unify e ctx token type_ required;
        required
    | _ -> type_
  in
  match (Core.force e.core type_, Ids.find_opt e.session.fields projection) with
  | VDef (data, spine), Some (record, index) when record = data -> (
      if Ids.mem e.session.irrelevant projection then
        irrelevant_projection e token;
      let info = Option.get (datatype_of e data) in
      let parameters = take info.parameters (arguments_of_spine spine) in
      (* Evaluating an entire eta constructor in its own clauses would
         re-enter the field being checked. Only select a visible helper
         whose clauses are already installed. *)
      let field =
        let fallback () = Proj (term, index, projection) in
        if e.active_copatterns = [] then fallback ()
        else
          match Core.spine_view [] term with
          | Def id, arguments
            when List.mem id e.active_copatterns
                 && not (Core.global e.core id).sealed -> (
              match Ids.find_opt e.session.copattern_fields id with
              | Some (owner, fields)
                when owner = data && fields.(index) <> Core.erased -> (
                  let auxiliary = fields.(index) in
                  match Core.global e.core auxiliary with
                  | {
                   sealed = false;
                   definition = Function { tree = Some _; _ };
                   _;
                  } ->
                      List.fold_left
                        (fun head arg -> App (head, arg))
                        (Def auxiliary) arguments
                  | _ -> fallback ())
              | _ -> fallback ())
          | _ -> fallback ()
      in
      (* The field itself retains the checked principal. Its type often
         needs only the record parameters, as in [p i .fst]. Computing
         the entire path here can expand a transport before selection. *)
      let principal =
        List.fold_left (instantiate_pi e)
          (Core.global e.core projection).type_value parameters
      in
      match Core.force e.core principal with
      | VPi (_, _, closure) ->
          let argument =
            if
              e.core.operand_capture = None
              && (not (Core.rewriting_active e.core))
              && Core.term_slots 0 closure.body land 1 = 0
            then VDef (Core.erased, [])
            else eval e ctx term
          in
          (field, Core.instantiate e.core closure argument)
      | _ -> raise (Internal "expected a function type"))
  | other, _ ->
      fail e token
        (Printf.sprintf "%s is not a field of %s" name (show e ctx other))

(* An overloaded projection: a name that fields with different projections
   share. Agda's [inferOrCheckProjApp] tells the candidates apart by the
   record type of the first visible argument, the principal argument, and
   refuses the name when that does not single out one projection. *)
let refuse_projection e token reason =
  fail e token
    (Printf.sprintf "cannot resolve the overloaded projection %s: %s"
       (text e token) reason)

(* The record that a type names, through a type made by applying a module.
   A type that is still unknown cannot choose: Agda waits for it, and agx
   refuses the name. *)
let principal_record e ctx token type_ =
  match force_indexed_type e type_ with
  | VDef (data, _) when Option.is_some (record_origin e data) ->
      Option.get (record_origin e data)
  | VFlex _ | VBlocked _ ->
      refuse_projection e token
        "the type of its principal argument is not yet known"
  | other ->
      refuse_projection e token
        (Printf.sprintf
           "its principal argument has type %s, which is not a record type"
           (show e ctx other))

(* An overloaded projection opened with [R {{...}}] already has a
   principal argument. Use the parameters of that record, including
   instance parameters, and check any written ones against them. *)
let project_known_instance ~check e ctx token origin projection_type principal
    type_ values before =
  let rec takes_instance values remaining =
    match (values, Core.force e.core remaining) with
    | [], VPi ({ visibility = Instance; _ }, domain, _) ->
        Core.convertible e.core ctx.level domain type_
    | value :: rest, VPi (binder, _, closure) when binder.visibility <> Explicit
      ->
        Core.tick e.core;
        takes_instance rest (Core.instantiate e.core closure value)
    | _ -> false
  in
  let rec parameters type_ values written =
    match (values, written) with
    | _, [] -> ()
    | [], argument :: _ ->
        fail e
          (tree_token e argument.arg_tree)
          "[InvalidProjectionParameter] unexpected projection parameter"
    | value :: values, argument :: rest -> (
        Core.tick e.core;
        match Core.force e.core type_ with
        | VPi (binder, domain, closure) ->
            let matches =
              binder.visibility = argument.arg_visibility
              &&
              match argument.arg_name with
              | None -> true
              | Some name -> String.equal name binder.name
            in
            (if matches then
               let supplied =
                 erased_position e binder.erased (fun () ->
                     check e ctx argument domain)
               in
               unify e ctx
                 (tree_token e argument.arg_tree)
                 (eval e ctx supplied) value);
            parameters
              (Core.instantiate e.core closure value)
              values
              (if matches then rest else written)
        | _ -> raise (Internal "projection telescope"))
  in
  if not (takes_instance values projection_type) then None
  else (
    parameters projection_type values before;
    Some (postfix_projection e ctx token principal type_ origin))

let instance_projection ~check e ctx token chosen projection_type principal
    type_ before =
  match alias_target chosen with
  | Global { id; prefix; _ } -> (
      match Ids.find_opt e.session.field_origins id with
      | Some (origin, position) when position >= prefix -> (
          match Core.force e.core type_ with
          | VDef (_, spine) when position = List.length spine ->
              let values = drop prefix (arguments_of_spine spine) in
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
    match Core.force e.core (Core.global e.core id).type_value with
    | VPi (_, domain, _) -> (
        match Core.force e.core domain with
        | VDef (data, _) -> record_origin e data = Some record
        | _ -> false)
    | _ -> false
  in
  let matches candidate =
    match alias_target candidate with
    | Global { id; _ } -> (
        match projection_origin e id with
        | Some origin -> (
            match Ids.find_opt e.session.fields origin with
            | Some (found, _) when found = record -> Some origin
            | _ -> None)
        | None -> (
            match Ids.find_opt e.session.field_scoped id with
            | Some (scoped, _)
              when not (Ids.mem e.session.not_projection_like id) ->
                if scoped = record then Some id else None
            | _ -> if first_argument id then Some id else None))
    | _ -> None
  in
  (* Within its module, a copy given a variable for the record value takes
     that variable already, so a group stands for another of its copies
     where there is one. *)
  let bound candidate =
    match alias_target candidate with
    | Global { id; _ } -> Ids.mem e.session.bound_copies id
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
            (List.rev_map (fun (key, _) -> (Core.global e.core key).name) found)
        )

(* An overloaded projection without a visible argument is chosen by the
   expected type: its first visible domain must be a record type, and the
   candidate is that record's own field. *)
let projection_for_expected e ctx token candidates expected =
  let rec visible ctx type_ =
    match Core.force e.core type_ with
    | VPi (binder, domain, closure) when binder.visibility <> Explicit ->
        let inner = bind e ctx "" binder domain in
        visible inner (Core.instantiate e.core closure (VRigid (ctx.level, [])))
    | VPi (_, domain, _) -> principal_record e ctx token domain
    | VFlex _ | VBlocked _ ->
        refuse_projection e token "its expected type is not yet known"
    | _ -> refuse_projection e token "it is not applied to a visible argument"
  in
  let record = visible ctx expected in
  match
    List.find_opt
      (function
        | Global { id; _ } -> (
            match Ids.find_opt e.session.fields id with
            | Some (found, _) -> found = record
            | None -> false)
        | _ -> false)
      candidates
  with
  | Some candidate -> candidate
  | None -> refuse_projection e token "no matching candidate found"

(* An argument of an application that is being checked against a type: one
   that is already a term, or one that waits to be checked against the
   domain it was matched with. *)
type operand =
  | Ready of term
  | Waiting of argument * value * bool * bool
      (** the domain, irrelevance, and erasure *)
  | Constrained of argument * value * value  (** the domain and placeholder *)
  | Erased_instance of int * binder * value * term
      (** the call site, instance domain, and evidence metavariable *)

type prepared_operands =
  | End
  | Prepared of {
      operand : operand @@ global;
      mutable delayed : bool;
      mutable checked : term or_null;
      rest : prepared_operands;
    }

(* The planner records operands in reverse order. Build the forward chain in
   the caller's region, where it lives across both checking phases. *)
let[@zero_alloc strict] rec prepare_operands reversed (prepared @ local)
    = exclave_
  match reversed with
  | [] -> prepared
  | operand :: rest ->
      prepare_operands rest
        (stack_
          Prepared { operand; delayed = false; checked = Null; rest = prepared })

(* The entire expected type can constrain the variables of a clause. *)
let rec clause_lambda (expr : Parse.expr) =
  match expr.form with
  | Parse.Ext_lambda _ | Parse.Absurd_lambda _ -> true
  | Parse.Paren inner -> clause_lambda inner
  | _ -> false

(* Check a term applied to arguments against the type the application is to
   have. While the rest of the function type does not depend on an argument,
   the argument is set aside; the result type is compared with the expected
   one first, and the arguments are checked after, so that they know what
   the result determines: [of λ ()] against [Reflects ⊥ false] learns from
   the result which type the absurd function is to have. An argument that
   the rest of the type depends on checks the pending arguments. Later
   independent arguments can still wait for an explicit function result.
   An overloaded constructor, section, or lambda with clauses can wait
   for the result through a typed metavariable.
   [check] checks one argument and [apply] applies a term to the arguments. *)
let check_application ~check ~apply e ctx token term type_
    (arguments : argument list) expected =
  (* A function written out whose argument type is not known yet has
     nothing to check its body against: [λ v → v refl] cannot tell whether
     [v] takes a hidden argument first. The other arguments may settle
     that, so such a function waits for them. *)
  let rec unknown_domain level type_ =
    match Core.force e.core type_ with
    | VFlex _ -> true
    | VPi (binder, domain, closure) ->
        if binder.visibility = Explicit then
          match Core.force e.core domain with VFlex _ -> true | _ -> false
        else
          unknown_domain (level + 1)
            (Core.instantiate e.core closure (VRigid (level, [])))
    | _ -> false
  in
  let rec written_function (expr : Parse.expr) =
    match expr.form with
    | Parse.Lambda _ -> true
    | Parse.Paren inner -> written_function inner
    | _ -> false
  in
  (* In [apply (map (λ p → …)) xs], the type of [xs] can decide
     whether [p] takes hidden arguments or is a path. *)
  let rec applied_lambda (expr : Parse.expr) =
    match expr.form with
    | Parse.Paren inner -> applied_lambda inner
    | Parse.Raw_app (_ :: arguments) -> List.exists written_function arguments
    | _ -> false
  in
  let rec unknown_result ~through_explicit level type_ =
    match Core.force e.core type_ with
    | VFlex _ -> true
    | VPi (binder, _, closure) -> (
        let result = Core.instantiate e.core closure (VRigid (level, [])) in
        if through_explicit || binder.visibility <> Explicit then
          unknown_result ~through_explicit (level + 1) result
        else match Core.force e.core result with VFlex _ -> true | _ -> false)
    | _ -> false
  in
  (* An absurd function needs its domain to be decidably empty. A
     metavariable in the domain may be solved by the result, as with
     [d ≢ n] against [Composite 4], so its check waits for that. *)
  let rec absurd_function (expr : Parse.expr) =
    match expr.form with
    | Parse.Absurd_lambda _ -> true
    | Parse.Paren inner -> absurd_function inner
    | _ -> false
  in
  let rec has_meta = function
    | Meta _ -> true
    | Var _ | Def _ | Con _ | Lit _
    | Sort
        ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
        | Level_universe | Size_universe ) ->
        false
    | Lam (_, body) | Proj (body, _, _) -> has_meta body
    | Pi (_, domain, body) | App (domain, body) ->
        has_meta domain || has_meta body
    | Sort (Universe level | Proposition level | Strict level) -> has_meta level
  in
  (* A composition can carry a pattern lambda inside one of its operands. *)
  let rec contains_clause (expr : Parse.expr) =
    match expr.form with
    | Parse.Ext_lambda _ | Parse.Absurd_lambda _ -> true
    | Parse.Paren inner -> contains_clause inner
    | Parse.Raw_app atoms -> List.exists contains_clause atoms
    | _ -> false
  in
  let rec clausal_operand = function
    | Mixfix.Leaf atom -> contains_clause atom
    | Mixfix.Apply (head, arguments) ->
        clausal_operand head || List.exists clausal_operand arguments
    | Mixfix.Operator (_, _, arguments)
    | Mixfix.Section (_, _, _, arguments)
    | Mixfix.Section_ends (_, _, _, arguments)
    | Mixfix.Section_holes (_, _, _, arguments) ->
        List.exists clausal_operand arguments
    | Mixfix.Section_operand _ -> false
  in
  (* A later operand can determine the record of an overloaded field,
     as in [iterate tail stream n]. Local names still shadow fields. *)
  let rec operand_entity (expr : Parse.expr) =
    match expr.form with
    | Parse.Paren inner -> operand_entity inner
    | Parse.Ident
      when expr.first <> expr.last || lookup ctx (text e expr.first) < 0 ->
        find_entity e expr
    | _ -> None
  in
  let overloaded_field = function
    | Some (Ambiguous _ as entity) -> Option.is_some (field_candidates e entity)
    | _ -> false
  in
  (* Expanding a pattern synonym builds checked operands with callbacks.
     An overloaded constructor cannot retain those for a postponed check.
     Delay the written synonym instead, before expansion. *)
  let rec needs_operand_type (atom : Parse.expr) =
    let overloaded_synonym = function
      | Some (Synonym [ { stands_for = P_con (_ :: _ :: _, _, _); _ } ])
      | Some (Synonym (_ :: _ :: _)) ->
          true
      | _ -> false
    in
    match atom.form with
    | Parse.Paren inner ->
        Core.tick e.core;
        needs_operand_type inner
    | Parse.Raw_app (head :: _) -> overloaded_synonym (operand_entity head)
    | _ ->
        let entity = operand_entity atom in
        overloaded_field entity || overloaded_synonym entity
  in
  (* In [ap (λ h → h {x}) p], the type of [p] supplies the hidden
     telescope of [h]. Keep the lambda as a constrained operand until
     the later arguments have been checked, without guessing a Pi. *)
  let rec hidden_application (atom : Parse.expr) =
    match atom.form with
    | Parse.Paren inner ->
        Core.tick e.core;
        hidden_application inner
    | Parse.Lambda
        ( [
            {
              visibility = Explicit;
              names = [ name ];
              type_ = None;
              pattern = None;
              _;
            };
          ],
          {
            form =
              Parse.Raw_app
                ({ form = Parse.Ident; first; last }
                :: { form = Parse.Braces _ | Parse.Double_braces _; _ }
                :: _);
            _;
          } ) ->
        first = last && String.equal (text e first) (text e name)
    | _ -> false
  in
  let needs_hidden_domain tree domain =
    match tree with
    | Mixfix.Leaf atom when hidden_application atom -> (
        match Core.force e.core domain with
        | VPi ({ visibility = Explicit; _ }, input, _) -> (
            match Core.force e.core input with VFlex _ -> true | _ -> false)
        | _ -> false)
    | _ -> false
  in
  (* In a map such as [λ x → λ where .fst → x .field; …], the
     projections of x need the domain of the outer lambda first. *)
  let returns_clauses = function
    | Mixfix.Leaf atom ->
        let rec nested (expr : Parse.expr) =
          match expr.form with
          | Parse.Lambda (_, body) -> clause_lambda body
          | Parse.Paren inner ->
              Core.tick e.core;
              nested inner
          | _ -> false
        in
        nested atom
    | _ -> false
  in
  let rec operand_kind = function
    | Mixfix.Section _ | Mixfix.Section_ends _ | Mixfix.Section_holes _ ->
        `Section
    | Mixfix.Leaf { Parse.form = Parse.Lambda (_, body); _ }
      when clause_lambda body ->
        `Clauses
    | Mixfix.Leaf { Parse.form = Parse.Ext_lambda _ | Parse.Absurd_lambda _; _ }
      ->
        `Clauses
    | Mixfix.Leaf { Parse.form = Parse.Paren inner; _ } ->
        Core.tick e.core;
        operand_kind (tree_of e ctx inner)
    | _ -> `Other
  in
  (* In path induction the motive can return a function with hidden
     binders. Compare the result before inserting the base case's
     implicit arguments, so they can refer to those binders. *)
  let delayed_base tree domain =
    let rec hidden_result = function
      | Pi (binder, _, body) ->
          Core.tick e.core;
          binder.visibility = Implicit
          || (binder.visibility = Explicit && hidden_result body)
      | _ -> false
    in
    let rec base (atom : Parse.expr) =
      match atom.form with
      | Parse.Paren inner ->
          Core.tick e.core;
          base inner
      | Parse.Raw_app (_ :: _ :: _) -> true
      | Parse.Ident -> (
          match operand_entity atom with
          | Some (Global { id; _ }) -> (
              match (Core.global e.core id).type_ with
              | Pi ({ visibility = Implicit; _ }, _, _) -> true
              | _ -> false)
          | _ -> false)
      | _ -> false
    in
    match (domain, expected) with
    | VFlex _, VPi ({ visibility = Explicit; _ }, _, closure)
      when Options.cubical e.options <> `None && hidden_result closure.body -> (
        match Core.force e.core domain with
        | VFlex (_, _ :: _) -> (
            (* A partially applied base can still take implicit arguments.
               Nested eliminators need the outer motive for the same reason. *)
            match tree with
            | Mixfix.Leaf atom -> base atom
            | Mixfix.Apply _ | Mixfix.Operator _ -> true
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  (* A section binds the open operand like a lambda. For example the
     eliminator's result in [[ inj₁ ∘_ , inj₂ ∘_ ]] can tell us that
     both missing operands start with implicit binders. *)
  let waits = function
    | Constrained _ | Erased_instance _ -> true
    | Waiting
        ( {
            arg_tree =
              ( Mixfix.Section _ | Mixfix.Section_ends _ | Mixfix.Section_holes _
              | Mixfix.Leaf { form = Parse.Paren _; _ } ) as tree;
            arg_binders = [];
            arg_checker = None;
            _;
          },
          domain,
          _,
          _ )
      when unknown_domain ctx.level domain && operand_kind tree = `Section ->
        true
    | Waiting
        ({ arg_tree; arg_binders = []; arg_checker = None; _ }, domain, _, _)
      when delayed_base arg_tree domain ->
        true
    | Waiting
        ({ arg_tree = Mixfix.Leaf atom; arg_checker = None; _ }, domain, _, _)
      ->
        (written_function atom && unknown_domain ctx.level domain)
        || (match domain with
           | VPi _ | VFlex _ ->
               unknown_domain ctx.level domain && needs_operand_type atom
           | _ -> false)
        || (applied_lambda atom
           &&
           match Core.force e.core domain with
           | VPi _ -> unknown_domain ctx.level domain
           | _ -> false)
        || clause_lambda atom
           && (unknown_domain ctx.level domain
              || unknown_result ~through_explicit:false ctx.level domain
              || has_meta (quote e ctx domain))
        || contains_clause atom
           && unknown_result ~through_explicit:true ctx.level domain
        || (absurd_function atom && has_meta (quote e ctx domain))
    | Waiting ({ arg_tree; arg_checker = None; _ }, domain, _, _) ->
        clausal_operand arg_tree
        && unknown_result ~through_explicit:true ctx.level domain
    | Waiting ({ arg_binders = _ :: _; arg_checker = Some _; _ }, domain, _, _)
      ->
        unknown_domain ctx.level domain
    | _ -> false
  in
  let checked operand =
    match operand with
    | Ready argument -> argument
    | Erased_instance (token, binder, domain, meta) ->
        ignore (Instances.resolve_binder ~meta e ctx token binder domain);
        App (Def Core.erased, meta)
    | Waiting (argument, domain, true, erased) ->
        e.erasing <- e.erasing + 1;
        let proof =
          erased_position e erased (fun () -> check e ctx argument domain)
        in
        e.erasing <- e.erasing - 1;
        App (Def Core.erased, proof)
    | Waiting (argument, domain, false, erased) ->
        erased_position e erased (fun () -> check e ctx argument domain)
    | Constrained (argument, domain, placeholder) -> (
        let term = check e ctx argument domain in
        let token = tree_token e argument.arg_tree in
        Core.set_origin e.core token;
        match Core.equate e.core ctx.level placeholder (eval e ctx term) with
        | () -> term
        | exception Mismatch ->
            fail e token "constructor conflicts with the expected result")
  in
  let rec mark_delayed (operands @ local) =
    match operands with
    | End -> ()
    | Prepared entry ->
        entry.delayed <- waits entry.operand;
        mark_delayed entry.rest
  in
  let rec check_eager (operands @ local) =
    match operands with
    | End -> ()
    | Prepared entry ->
        if not entry.delayed then entry.checked <- This (checked entry.operand);
        check_eager entry.rest
  in
  let prepare operands = exclave_
    let prepared = prepare_operands operands End in
    mark_delayed prepared;
    check_eager prepared;
    prepared
  in
  let rec finish term (operands @ local) =
    match operands with
    | End -> term
    | Prepared entry ->
        let argument =
          match entry.checked with
          | This term -> term
          | Null -> checked entry.operand
        in
        finish (App (term, argument)) entry.rest
  in
  let rec has_delayed_clauses (operands @ local) =
    match operands with
    | End -> false
    | Prepared entry ->
        (entry.delayed
        &&
        match entry.operand with
        | Waiting (argument, _, _, _) -> clausal_operand argument.arg_tree
        | _ -> false)
        || has_delayed_clauses entry.rest
  in
  (* In a right-associated chain [X ⟨ p ⟩ Y ⟨ q ⟩ rest], the next
     application supplies the intermediate type Y explicitly. Check that
     suffix before inferring Y from a dependent pair inside p. *)
  let chain =
    match (term, arguments) with
    | Def id, [ _; _; { arg_tree = Mixfix.Operator (name, _, [ _; _; _ ]); _ } ]
      ->
        String.equal (Core.short_name (Core.global e.core id).name) name
    | _ -> false
  in
  (* A bare polymorphic step needs its hidden parameters inferred.
     A written application can already determine the intermediate
     universe from its own arguments. Leave it in source order. *)
  let implicit_step argument =
    match argument with
    | {
     arg_tree = Mixfix.Leaf ({ form = Parse.Ident; _ } as atom);
     arg_binders = [];
     arg_checker = None;
     _;
    } -> (
        match operand_entity atom with
        | Some (Global { id; _ }) -> (
            match (Core.global e.core id).type_ with
            | Pi ({ visibility = Implicit; _ }, _, _) -> true
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  let rec build term = function
    | [] -> term
    | (Waiting (_, _, false, false) as tail)
      :: (Waiting (argument, _, false, false) as step)
      :: earlier
      when chain
           && (earlier = []
              || implicit_step argument
                 && List.for_all
                      (function Ready _ -> true | _ -> false)
                      earlier) ->
        (* The implicit intermediate and final types may follow the
           explicit first type. Apply only already prepared arguments
           before checking the suffix, then retain the written order. *)
        let term = build term earlier in
        let suffix = checked tail in
        App (App (term, checked step), suffix)
    | [ operand ] ->
        (* Classification may force a type even without another operand. *)
        ignore (waits operand);
        App (term, checked operand)
    | operands ->
        let prepared = prepare operands in
        finish term prepared [@nontail]
  in
  let in_order term operands type_ arguments =
    let term, type_ = apply e ctx token (build term operands) type_ arguments in
    check_implicit e ctx token term type_ expected
  in
  (* Every argument was set aside and the result is not rigid: the arguments
     that do not wait are checked, then the result is compared, then those
     that waited for it. *)
  let result_between term operands type_ =
    let prepared = prepare operands in
    let hole = Def Core.erased in
    let applied = check_implicit e ctx token hole type_ expected in
    (* The comparison can give a blocked family its head. Retry its earlier
       equations before checking the operand that needs the family. *)
    if Core.postponed e.core <> [] && has_delayed_clauses prepared then
      finish_declaration ~defer:true e (Core.meta_count e.core);
    let rec hidden term arguments =
      if term == hole then arguments
      else
        match term with
        | App (fn, argument) -> hidden fn (argument :: arguments)
        | _ -> raise (Internal "implicit arguments")
    in
    List.fold_left
      (fun term argument -> App (term, argument))
      (finish term prepared) (hidden applied [])
  in
  (* [r .π] is a projection, not an operand. *)
  let operand (argument : argument) =
    match argument.arg_tree with
    | Mixfix.Leaf { form = Parse.Dot _; _ } -> false
    | _ -> true
  in
  (* Whether the rest of the type depends on the argument. An occurrence
     among the arguments of a metavariable may be gone once it is solved, as
     the level of a datatype in the result is; then the value decides. *)
  let uses = Core.telescope_uses type_ arguments in
  let depends binder domain (closure : closure) =
    let semantic () =
      mentions e
        (bind e ctx "" binder domain)
        ctx.level
        (Core.instantiate e.core closure (VRigid (ctx.level, [])))
    in
    match Core.indexed_occurrence uses closure.body with
    | Absent -> false
    | Rigid_use -> true
    | Under_meta -> semantic ()
    | Unindexed ->
        Core.free_in 0 closure.body
        && (Core.free_rigidly 0 closure.body || semantic ())
  in
  let is_overloaded = function
    | Some (Constructors (_ :: _ :: _)) -> true
    | _ -> false
  in
  let rec overloaded ~bare = function
    | Mixfix.Section_operand _ -> false
    | Mixfix.Apply (head, _) -> overloaded ~bare:true head
    | Mixfix.Operator (name, origin, _)
    | Mixfix.Section (_, name, origin, _)
    | Mixfix.Section_ends (name, origin, _, _)
    | Mixfix.Section_holes (name, origin, _, _) ->
        let scope =
          if qualified_operator origin then qualifier e origin
          else if lookup ctx name < 0 then Some e.scope
          else None
        in
        is_overloaded
          (Option.bind scope (fun scope ->
               Option.map
                 (fun entry -> entry.Scope.entity)
                 (Scope.find scope name)))
    | Mixfix.Leaf atom -> (
        match atom.form with
        | Parse.Paren inner -> overloaded ~bare (tree_of e ctx inner)
        | Parse.Ident ->
            let entity = operand_entity atom in
            (bare && is_overloaded entity) || overloaded_field entity
        | _ -> false)
  in
  let has_lambda argument =
    match argument.arg_tree with
    | Mixfix.Leaf atom -> written_function atom || clause_lambda atom
    | _ -> false
  in
  let has_clauses = function
    | { arg_tree = Mixfix.Leaf atom; arg_checker = None; _ } ->
        clause_lambda atom
    | _ -> false
  in
  let function_result =
    match expected with
    | VPi ({ visibility = Explicit; _ }, _, _) -> true
    | _ -> false
  in
  (* A shared datatype head pins the carrier without predicting the codomain. *)
  let constrain_function_domain result =
    match (result, expected) with
    | VPi (given, input, _), VPi (wanted, expected_input, _)
      when given.visibility = Explicit
           && wanted.visibility = Explicit
           && given.irrelevant = wanted.irrelevant -> (
        match (Core.force e.core input, Core.force e.core expected_input) with
        | (VDef (id, _) as input), (VDef (expected_id, _) as expected_input)
          when id = expected_id && datatype_of e id <> None ->
            unify e ctx token input expected_input
        | _ -> ())
    | _ -> ()
  in
  let rec returns_type level type_ =
    match Core.force e.core type_ with
    | VPi (_, _, closure) ->
        returns_type (level + 1)
          (Core.instantiate e.core closure (VRigid (level, [])))
    | VSort _ -> true
    | _ -> false
  in
  (* In [combine _ ... (pass λ { ... })], the result can fix the
     missing map before the clauses apply it to a constructor. Scan
     once, only for a leading explicit hole and a final clause operand. *)
  let map_before_clauses =
    match arguments with
    | {
        arg_tree = Mixfix.Leaf { form = Parse.Underscore; _ };
        arg_visibility = Explicit;
        arg_checker = None;
        _;
      }
      :: rest ->
        let rec last = function
          | [] -> false
          | [ argument ] ->
              argument.arg_checker = None && clausal_operand argument.arg_tree
          | _ :: tail ->
              Core.tick e.core;
              last tail
        in
        last rest
    | _ -> false
  in
  (* In an indexed eliminator the result can fix the motive of the
     following lambda. Avoid specializing that lambda while consuming an
     explicit index which precedes the hidden family. *)
  let index_before_family (argument : argument) (closure : closure) =
    match argument.arg_tree with
    | Mixfix.Leaf { form = Parse.Underscore; _ }
      when function_result && Options.cubical e.options <> `None -> (
        match closure.body with
        | Pi ({ visibility = Implicit; _ }, Pi _, _)
        | Pi
            ( { visibility = Explicit; _ },
              _,
              Pi ({ visibility = Implicit; _ }, Pi _, _) ) ->
            true
        | _ -> false)
    | _ -> false
  in
  let absurd_later =
    List.exists (function
      | { arg_tree = Mixfix.Leaf atom; arg_checker = None; _ } ->
          absurd_function atom
      | _ -> false)
  in
  (* In dependent composition, [(x y : A) → B x y] can fix the family
     required by [{x y : A} → B x y → …]. Checking a polymorphic consumer
     first would specialize [B] at its own hidden indices. *)
  let supplies_relation operands producer =
    let rec relation visibility level type_ =
      match Core.force e.core type_ with
      | VPi (binder, _, body)
        when binder.visibility = visibility && level < ctx.level + 2 ->
          relation visibility (level + 1)
            (Core.instantiate e.core body (VRigid (level, [])))
      | VPi (binder, domain, _)
        when visibility = Implicit
             && binder.visibility = Explicit
             && level = ctx.level + 2 ->
          relation Explicit level domain
      | VFlex (id, EApp (VRigid (y, [])) :: EApp (VRigid (x, [])) :: _)
        when visibility = Explicit
             && level = ctx.level + 2
             && x = ctx.level
             && y = ctx.level + 1 ->
          id
      | _ -> -1
    in
    match operands with
    | Waiting
        ( { arg_tree = Mixfix.Leaf { form = Parse.Ident; _ }; _ },
          (VPi ({ visibility = Implicit; _ }, _, _) as consumer),
          false,
          false )
      :: _ ->
        let family = relation Implicit ctx.level consumer in
        family >= 0 && relation Explicit ctx.level producer = family
    | _ -> false
  in
  (* In [whisker (proof p x) f], the proof is checked under an inserted
     [{z : Z}]. Instance search must wait while [Z] could be a record
     with instance fields. The independent map [f : (z : Z) → ...] and
     the result can give that binder its type before we open the proof. *)
  let supplies_hidden_input operands producer =
    match (operands, producer) with
    | ( Waiting
          ( {
              arg_tree = Mixfix.Leaf { form = Parse.Paren _; _ };
              arg_checker = None;
              arg_binders = [];
              _;
            },
            VPi ({ visibility = Implicit; _ }, hidden, _),
            false,
            false )
        :: _,
        VPi ({ visibility = Explicit; _ }, input, _) ) -> (
        match (Core.force e.core hidden, Core.force e.core input) with
        | VFlex (a, _), VFlex (b, _) when a = b ->
            Core.convertible e.core ctx.level hidden input
        | _ -> false)
    | _ -> false
  in
  (* In a congruence the lambda takes an element of the path's
     carrier. A projection of that element can itself be a path.
     Compare at a fresh point without solving the unknown domain. *)
  let supplies_domain domain family =
    match Core.force e.core domain with
    | VPi ({ visibility = Explicit; _ }, input, _) ->
        let point = VRigid (ctx.level + 1, []) in
        Core.convertible e.core (ctx.level + 2) input
          (Core.apply e.core family point)
    | _ -> false
  in
  let rec plan term applied_family defer_functions type_
      (arguments : argument list) operands =
    match (Core.force e.core type_, arguments) with
    | ( VPi (binder, domain, ({ body = Pi (next, input, _); _ } as closure)),
        family :: proof :: rest )
      when Options.cubical e.options <> `None
           && binder.visibility = Explicit
           && next.visibility = Explicit
           && (not
                 (binder.erased || binder.irrelevant || next.erased
                || next.irrelevant))
           && family.arg_visibility = Explicit
           && proof.arg_visibility = Explicit
           && family.arg_name = None && proof.arg_name = None
           && has_lambda family && operand proof
           && (not (has_lambda proof))
           && unknown_domain ctx.level domain
           &&
           let path =
             Core.eval e.core (VRigid (ctx.level, []) :: closure.env) input
           in
           match path_type e path with
           | Some (_, line, _, _) ->
               (returns_type ctx.level domain || supplies_domain domain line)
               && not
                    (Core.free_in 0 input
                    && mentions e (bind e ctx "" binder domain) ctx.level path)
           | None -> false ->
        (* In [subst (λ p → ...) q], the path [q] can determine whether
           [p i] is interval application. Its domain is independent of
           the family. Check it first, but apply in source order. *)
        let input =
          Core.eval e.core (VDef (Core.erased, []) :: closure.env) input
        in
        let path = check e ctx proof input in
        (* Inferring the path through a square can leave equations waiting
           on its faces. Retry them before classifying the motive's binder. *)
        if Core.postponed e.core <> [] && unknown_domain ctx.level domain then
          finish_declaration ~defer:true e (Core.meta_count e.core);
        let motive = check e ctx family domain in
        let next = Core.instantiate e.core closure (eval e ctx motive) in
        let result = instantiate_pi e next (eval e ctx path) in
        plan term applied_family defer_functions result rest
          (Ready path :: Ready motive :: operands)
    | VPi (binder, domain, closure), [ argument ]
      when binder.visibility = Explicit
           && (not (binder.irrelevant || binder.erased))
           && argument.arg_visibility = Explicit
           && argument.arg_name = None && argument.arg_binders = []
           && argument.arg_checker = None
           && operand argument
           && supplies_hidden_input operands domain ->
        check_final term applied_family defer_functions operands argument domain
          closure
    | VPi (binder, domain, closure), argument :: rest
      when binder.visibility = argument.arg_visibility
           && (match argument.arg_name with
              | None -> true
              | Some name -> String.equal name binder.name)
           && operand argument
           && not (depends binder domain closure) ->
        plan term applied_family defer_functions
          (Core.instantiate e.core closure (VDef (Core.erased, [])))
          rest
          (Waiting (argument, domain, binder.irrelevant, binder.erased)
          :: operands)
    | ( VPi (binder, domain, closure),
        ({
           arg_visibility = Explicit;
           arg_name = None;
           arg_tree = Mixfix.Leaf { form = Parse.Ident; first; last };
           arg_binders = [];
           arg_checker = None;
         } as argument)
        :: [] )
      when binder.visibility = Explicit
           && (not binder.irrelevant)
           && (((not binder.erased) && supplies_relation operands domain)
              || first = last
                 && List.exists
                      (function
                        | Waiting _ as operand -> waits operand | _ -> false)
                      operands
                 && lookup ctx (text e first) >= 0) ->
        (* The final name can determine the domains of earlier functions
           even when the result type depends on its value. *)
        check_final term applied_family defer_functions operands argument domain
          closure
    | VPi (binder, domain, closure), argument :: (_ :: _ as rest)
      when map_before_clauses
           && binder.visibility = Explicit
           && (not (binder.erased || binder.irrelevant))
           && argument.arg_visibility = Explicit
           && argument.arg_name = None
           && argument.arg_checker = None
           && operand argument
           && not (clausal_operand argument.arg_tree) ->
        let argument = check e ctx argument domain in
        let result = Core.instantiate e.core closure (eval e ctx argument) in
        plan term applied_family defer_functions result rest
          (Ready argument :: operands)
    | ( VPi (binder, domain, closure),
        ({
           arg_visibility = Explicit;
           arg_name = None;
           arg_tree;
           arg_binders = [];
           arg_checker = None;
           _;
         } as argument)
        :: rest )
      when binder.visibility = Explicit
           && (not binder.irrelevant)
           && ((returns_clauses arg_tree && unknown_domain ctx.level domain)
              || unknown_result ~through_explicit:false ctx.level domain
              || List.exists has_lambda rest
                 && unknown_result ~through_explicit:true ctx.level domain) ->
        let overloaded = overloaded ~bare:(rest = []) arg_tree in
        let kind = operand_kind arg_tree in
        let defer_functions =
          defer_functions
          || (not overloaded)
             && (kind <> `Other
                || List.exists
                     (fun argument ->
                       has_lambda argument
                       || operand_kind argument.arg_tree <> `Other)
                     rest)
        in
        if
          overloaded || defer_functions
          || (not binder.erased) && rest <> []
             && needs_hidden_domain arg_tree domain
        then (
          (* A function such as [zip _,_ (λ f g p → …)] can need its result
             family before checking the lambda. Keep the earlier operands in
             the dependent types with checked placeholders. *)
          let origin = tree_token e arg_tree in
          Core.set_origin e.core origin;
          let meta = Core.meta_count e.core in
          let placeholder = eval e ctx (typed_meta e ctx origin domain) in
          let result = Core.instantiate e.core closure placeholder in
          let operands =
            Constrained (argument, domain, placeholder) :: operands
          in
          match kind with
          | `Section ->
              Core.preserve_meta_scope e.core meta (stack_ fun () ->
                  plan term applied_family defer_functions result rest operands)
              [@nontail]
          | `Clauses | `Other ->
              plan term applied_family defer_functions result rest operands)
        else in_order term operands type_ arguments
    | VPi (binder, domain, closure), ([] | { arg_visibility = Explicit; _ } :: _)
      when binder.visibility = Implicit && binder.irrelevant ->
        Core.set_origin e.core token;
        let evidence =
          irrelevant_meta e ctx token ~erased:binder.erased domain
        in
        plan term applied_family defer_functions
          (Core.instantiate e.core closure (eval e ctx evidence))
          arguments
          (Ready evidence :: operands)
    | VPi (binder, domain, closure), ([] | { arg_visibility = Explicit; _ } :: _)
      when binder.visibility = Implicit ->
        Core.set_origin e.core token;
        let meta = omitted_meta e ctx token binder closure domain in
        plan term applied_family defer_functions
          (Core.instantiate e.core closure (eval e ctx meta))
          arguments (Ready meta :: operands)
    | VPi (binder, domain, closure), ([] | { arg_visibility = Explicit; _ } :: _)
      when binder.visibility = Instance
           && binder.irrelevant
           &&
           match arguments with
           | [] -> true
           | argument :: _ -> has_clauses argument || absurd_later arguments ->
        let evidence = Instances.irrelevant_evidence e ctx token in
        plan term applied_family defer_functions
          (Core.instantiate e.core closure
             (eval e ctx (App (Def Core.erased, evidence))))
          arguments
          (Erased_instance (token, binder, domain, evidence) :: operands)
    | ( VPi (binder, domain, closure),
        ({ arg_visibility = Explicit; _ } as argument) :: _ )
      when binder.visibility = Instance
           && (not binder.irrelevant) && has_clauses argument ->
        (* The result can determine the family matched by a later lambda
           pattern. Keep planning after inserting the instance, so the
           lambda sees that family before it splits on a constructor. *)
        let term, next =
          insert_instance e ctx
            (tree_token e argument.arg_tree)
            (build term operands) binder domain closure
        in
        plan term applied_family defer_functions next arguments []
    | ((VPi _ | VFlex _) as result), [] ->
        (* A metavariable can become a function with hidden arguments when
           its inputs are checked, as with [proj₁ p] for a pair of
           polymorphic functions. *)
        if applied_family then constrain_function_domain result;
        result_between term operands type_
    | result, [] when Option.is_some (Sizes.size_type e expected) ->
        (* A size is compared with a bounded size type by its value, once
           it is built. *)
        let term = build term operands in
        Sizes.subtype
          ~value:(lazy (eval e ctx term))
          e ctx token result expected;
        term
    | result, [] ->
        Sizes.subtype e ctx token (comparison_family e type_ result) expected;
        build term operands
    | VPi (binder, domain, closure), argument :: (_ :: _ as rest)
      when (function_result || chain)
           && binder.visibility = Explicit
           && argument.arg_visibility = Explicit
           && Option.is_none argument.arg_name
           && (not binder.irrelevant) && operand argument
           && (returns_type ctx.level domain
              || index_before_family argument closure) ->
        (* A type or family that occurs in the result must be checked first.
           The resulting type can then guide the remaining proofs. *)
        let term = build term operands in
        let argument = check e ctx argument domain in
        let result = Core.instantiate e.core closure (eval e ctx argument) in
        plan (App (term, argument)) true defer_functions result rest []
    | VPi (binder, domain, closure), argument :: rest
      when binder.visibility = argument.arg_visibility
           && (match argument.arg_name with
              | None -> true
              | Some name -> String.equal name binder.name)
           && operand argument && absurd_later rest ->
        (* A dependent argument is checked in place, so that a later absurd
           function can still wait for the result. *)
        let argument = check e ctx argument domain in
        let result = Core.instantiate e.core closure (eval e ctx argument) in
        plan term applied_family defer_functions result rest
          (Ready argument :: operands)
    | ( VPi ({ visibility = Explicit; _ }, _, _),
        ({ arg_visibility = Explicit; _ } as index)
        :: ({ arg_visibility = Implicit; _ } as hidden)
        :: (next :: _ as rest) )
      when returns_clauses next.arg_tree ->
        (* Consume the dependent index and written carrier before the
           result determines the source of the following map. *)
        let term, result =
          apply e ctx token (build term operands) type_ [ index; hidden ]
        in
        plan term applied_family defer_functions result rest []
    | ( VPi ({ visibility = Implicit; _ }, _, _),
        ({ arg_visibility = Implicit; _ } as argument) :: (next :: _ as rest) )
    | ( VPi
          ( { visibility = Explicit; _ },
            _,
            { body = Pi ({ visibility = Instance; _ }, _, _); _ } ),
        ({ arg_visibility = Explicit; arg_name = None; _ } as argument)
        :: (next :: _ as rest) )
      when has_clauses next
           || returns_clauses next.arg_tree
           ||
           match (argument.arg_visibility, rest) with
           | ( Implicit,
               [
                 {
                   arg_visibility = Explicit;
                   arg_tree = Mixfix.Leaf atom;
                   arg_checker = None;
                   _;
                 };
               ] ) ->
               applied_lambda atom
           | _ -> false ->
        (* A written hidden argument can skip earlier binders by name.
           An explicit index can also determine a following instance.
           Consume it with the ordinary insertion rules, then let the
           result determine the type of the following clauses or the
           domain of a lambda in the final application. *)
        let term, result =
          apply e ctx token (build term operands) type_ [ argument ]
        in
        plan term applied_family defer_functions result rest []
    | _ -> in_order term operands type_ arguments
  and check_final term applied_family defer_functions operands argument domain
      closure =
    let argument = check e ctx argument domain in
    let result = Core.instantiate e.core closure (eval e ctx argument) in
    plan term applied_family defer_functions result []
      (Ready argument :: operands)
  in
  plan term false false type_ arguments []

(* A visible identifier gives a type head without checking its expression.
   Use only rigid datatype heads as evidence against a candidate. In
   particular, a result that depends on a constructor parameter may stay
   unknown until that constructor's term is actually checked. *)
let constructor_from_arguments e ctx ids (arguments : argument list) =
  let datatype_head = function
    | VDef (id, _) when datatype_of e id <> None -> id
    | _ -> -1
  in
  let rec operand_head level type_ =
    match Core.force e.core type_ with
    | VPi (binder, _, closure) when binder.visibility <> Explicit ->
        Core.tick e.core;
        operand_head (level + 1)
          (Core.instantiate e.core closure (VRigid (level, [])))
    | other -> datatype_head other
  in
  let named_head expr =
    let index =
      if expr.Parse.first = expr.last then lookup ctx (text e expr.first)
      else -1
    in
    if index >= 0 then operand_head ctx.level (List.nth ctx.types index)
    else
      match Option.map alias_target (find_entity e expr) with
      | Some (Global { id; prefix; _ }) ->
          let _, type_ = global_reference e ctx id prefix in
          operand_head ctx.level type_
      | Some (Generalizable index) when e.generalizing <> None ->
          let _, type_ = e.hooks.generalize e index in
          operand_head ctx.level type_
      | _ -> -1
  in
  let rec atom_head (expr : Parse.expr) =
    match expr.form with
    | Parse.Ident -> named_head expr
    | Parse.Paren inner -> atom_head inner
    | _ -> -1
  in
  let heads =
    List.filter_map
      (fun argument ->
        Core.tick e.core;
        match argument with
        | {
         arg_visibility = Explicit;
         arg_tree = Mixfix.Leaf atom;
         arg_binders = [];
         arg_checker = None;
         _;
        } ->
            Some (atom_head atom)
        | { arg_visibility = Explicit; _ } -> Some (-1)
        | _ -> None)
      arguments
  in
  let rec matches level heads type_ =
    match heads with
    | [] -> true
    | actual :: rest -> (
        Core.tick e.core;
        match Core.force e.core type_ with
        | VPi (binder, domain, closure) ->
            if binder.visibility <> Explicit then
              matches (level + 1) heads
                (Core.instantiate e.core closure (VRigid (level, [])))
            else
              (actual < 0
              ||
              let expected = operand_head level domain in
              expected < 0 || actual = expected)
              && (rest = []
                 || matches (level + 1) rest
                      (Core.instantiate e.core closure (VRigid (level, []))))
        | target -> (
            (* A path constructor can consume a visible interval after
               its fields. Keep that candidate until the expected
               datatype or another rigid operand selects the owner. *)
            match path_type e target with
            | Some (_, family, _, _) ->
                (actual < 0 || builtin e "INTERVAL" = Some actual)
                && (rest = []
                   || matches (level + 1) rest
                        (Core.apply e.core family (VRigid (level, []))))
            | None -> false))
  in
  let rec choose selected = function
    | [] -> selected
    | id :: rest ->
        Core.tick e.core;
        if matches ctx.level heads (Core.global e.core id).type_value then
          match selected with None -> choose (Some id) rest | Some _ -> None
        else choose selected rest
  in
  if heads = [] then None else choose None ids

(* Overloaded path constructors are owned by the datatype at a fresh
   point of the path family. The resulting head is only a candidate
   filter. The ordinary application check still verifies every endpoint. *)
let rec constructor_result_head e level type_ =
  Core.tick e.core;
  match force_indexed_type e type_ with
  | VPi (_, _, closure) ->
      constructor_result_head e (level + 1)
        (Core.instantiate e.core closure (VRigid (level, [])))
  | VDef (data, _) when datatype_of e data <> None -> Some data
  | VDef _ as target -> (
      match path_type e target with
      | Some (_, family, _, _) ->
          constructor_result_head e (level + 1)
            (Core.apply e.core family (VRigid (level, [])))
      | None -> None)
  | _ -> None

(* Later operands or local uses can determine which datatype this builds.
   The deferred work owns syntax and lexical data only. *)
let postpone_constructor e ctx token ~use ids arguments expected =
  let no_instance_arguments id =
    let rec fields parameters type_ =
      Core.tick e.core;
      match type_ with
      | Pi (_, _, rest) when parameters > 0 -> fields (parameters - 1) rest
      | Pi ({ visibility = Instance; _ }, _, _) -> false
      | Pi ({ visibility = Implicit; _ }, _, rest) -> fields 0 rest
      | Pi (_, _, rest) when arguments <> [] -> fields 0 rest
      | _ -> true
    in
    let constructor = constructor_of e id in
    fields constructor.parameters (Core.global e.core id).type_
  in
  if
    not
      (List.for_all (fun arg -> Option.is_none arg.arg_checker) arguments
      && List.for_all no_instance_arguments ids)
  then fail e token "ambiguous constructor: the expected type is not yet known";
  let operands =
    match arguments with
    | [] -> Bare_constructor use
    | arguments ->
        Written_constructor
          {
            use;
            operands =
              List.map
                (fun argument ->
                  {
                    constructor_visibility = argument.arg_visibility;
                    constructor_name = argument.arg_name;
                    constructor_tree = argument.arg_tree;
                    constructor_binders = argument.arg_binders;
                  })
                arguments;
            operand_scope = e.scope;
            operand_fixities = e.fixities;
            operand_notations = e.field_notations;
            operand_erasing = e.erasing;
            operand_compile_time = e.compile_time;
          }
  in
  Core.set_origin e.core token;
  let constructor_meta = Core.meta_count e.core in
  let term = typed_meta e ctx token expected in
  e.constructor_obligations <-
    {
      constructor_ctx = ctx;
      constructor_meta;
      constructor_placeholder = eval e ctx term;
      constructor_type = expected;
      constructor_token = token;
      constructor_candidates = ids;
      constructor_operands = operands;
    }
    :: e.constructor_obligations;
  term

(* Check the unique candidate as an ordinary constructor. Only a datatype
   value expected directly in this context supplies its parameters. *)
let check_constructor ~apply ~check e ctx token ~use ids arguments expected =
  (* An absurd function or a function given by clauses among the operands
     needs its domain, which the result type may determine:
     [cons (λ ()) none] against [Fresh (x ∷ [])], or
     [(λ { (there ()) }) ∷ …] against [Apart (0 ∷ 1 ∷ [])]. Such an
     application is checked as a function application, which compares the
     result first, as Agda postpones the lambda until its type is known. *)
  (* In [inf (proof , λ where ...)], the result fixes the indices
     needed inside the pair. Inspect just the immediate application so
     nested constructors do not rescan every descendant. *)
  let rec needs_result (expr : Parse.expr) =
    match expr.form with
    | Parse.Paren inner -> needs_result inner
    | Parse.Raw_app atoms -> List.exists clause_lambda atoms
    | _ -> clause_lambda expr
  in
  let clause_operand = function
    | { arg_tree = Mixfix.Leaf atom; arg_checker = None; _ } ->
        needs_result atom
    | _ -> false
  in
  let check_id id parameters =
    warn_constructor_use e use ids id;
    let fixed, arguments = written_parameters ~check e ctx token id arguments in
    let parameters =
      match fixed with
      | [] -> parameters
      | fixed ->
          check_fixed_parameters e ctx token fixed parameters;
          let rec drop count list =
            match list with
            | _ :: rest when count > 0 -> drop (count - 1) rest
            | _ -> list
          in
          fixed @ drop (List.length fixed) parameters
    in
    let type_, arguments =
      constructor_fields ~check ~fixed:(List.length fixed) e ctx id parameters
        arguments
    in
    if List.exists clause_operand arguments then
      check_application ~check ~apply e ctx token (Con id) type_ arguments
        expected
    else
      let term, type_ = apply e ctx token (Con id) type_ arguments in
      check_implicit e ctx token term type_ expected
  in
  let choose message = function
    | [ id ] -> id
    | candidates -> (
        match constructor_from_arguments e ctx candidates arguments with
        | Some id -> id
        | None -> fail e token message)
  in
  let of_datatype data =
    List.filter
      (fun id ->
        Core.tick e.core;
        (constructor_of e id).datatype = data)
      ids
  in
  let known_candidates data =
    match ids with
    | [ _ ] -> ids
    | _ -> (
        match of_datatype data with
        | [] ->
            fail e token
              ("no constructor of this name builds " ^ show e ctx expected)
        | candidates -> candidates)
  in
  match Core.force e.core expected with
  | VDef (data, spine) when datatype_of e data <> None ->
      let id = choose "ambiguous constructor" (known_candidates data) in
      let info = constructor_of e id in
      let parameters =
        if info.datatype = data then
          take info.parameters (arguments_of_spine spine)
        else []
      in
      check_id id parameters
  | type_ -> (
      match ids with
      | [ id ] -> check_id id []
      | _ -> (
          match constructor_result_head e ctx.level type_ with
          | Some data ->
              check_id
                (choose "ambiguous constructor" (known_candidates data))
                []
          | None -> (
              match
                if arguments = [] then None
                else constructor_from_arguments e ctx ids arguments
              with
              | Some id -> check_id id []
              | None
                when match type_ with
                     | VFlex _ | VPi _ -> true
                     | VBlocked (_, _, blocker) -> blocker >= 0
                     | _ -> Option.is_some (path_type e type_) ->
                  postpone_constructor e ctx token ~use ids arguments expected
              | None ->
                  fail e token
                    "ambiguous constructor: the expected type is not yet known")
          ))

type record_value = Written_field of Parse.expr | Module_field of int * entity

(* A record can be selected by its written field names when its type is
   missing. Search the current lexical scope, including qualified names.
   The same binding can be reached by several paths. Each candidate is a
   record type and the number of arguments it takes from the context. *)
let records_with_fields e fields =
  let matches projections =
    let rec find token index =
      index < Array.length projections
      &&
      (Core.tick e.core;
       let projection = Core.global e.core projections.(index) in
       Lex.matches e.tokens token (Core.short_name projection.name)
       || find token (index + 1))
    in
    List.for_all (fun (field, _) -> find field 0) fields
  in
  let matching id =
    match record_origin e id with
    | None -> false
    | Some record -> (
        match datatype_of e record with
        | Some info -> matches info.projections
        | None -> raise (Internal "record origin"))
  in
  let candidates = ref [] in
  let rec consider = function
    | Global { id; prefix; _ } -> (
        let same (other, _) = Int.equal other id in
        match List.find_opt same !candidates with
        | Some (_, captured) ->
            if prefix > captured then
              candidates :=
                (id, prefix)
                :: List.filter (fun entry -> not (same entry)) !candidates
        | None -> if matching id then candidates := (id, prefix) :: !candidates)
    | Ambiguous entities ->
        List.iter
          (fun entity ->
            Core.tick e.core;
            consider entity)
          entities
    | _ -> ()
  in
  let rec search = function
    | [] -> ()
    | scope :: rest ->
        Scope.fold_names scope () (fun _ entry () ->
            Core.tick e.core;
            consider entry.Scope.entity);
        let rest =
          Scope.fold_modules scope rest (fun _ child pending ->
              Core.tick e.core;
              child :: pending)
        in
        search rest
  in
  search [ e.scope ];
  List.rev !candidates

(* The type of a record expression whose fields select the record [id]: the
   record applied to metavariables for the parameters it does not take from
   the context. *)
let infer_record_type e ctx token (id, prefix) =
  let head, type_ = global_reference e ctx id prefix in
  let rec parameters value type_ =
    match Core.force e.core type_ with
    | VPi (binder, domain, closure)
      when (not binder.irrelevant) && binder.visibility <> Instance ->
        let argument = eval e ctx (typed_meta e ctx token domain) in
        parameters
          (Core.apply e.core value argument)
          (Core.instantiate e.core closure argument)
    | VPi _ ->
        unsupported e token
          "inferring an instance or irrelevant record parameter"
    | VSort _ -> value
    | _ -> raise (Internal "record type parameter telescope")
  in
  parameters (eval e ctx head) type_

(* Agda scope checks an expression that it then ignores: the right-hand side
   of an absurd clause, or the value of a field that the record does not
   have. Each name must be in scope and each operator application must
   parse, but nothing is type checked. [bound] are the variables the
   expression sees besides those of [ctx]. The result is [false] for a form
   this check does not follow, such as a let or a pattern-matching lambda,
   and for an ambiguous name; the caller refuses the expression then. *)
let scope_only e ctx bound (expr : Parse.expr) =
  let scoped scope token spelling =
    match Scope.find scope spelling with
    | Some { entity = Ambiguous _; _ } -> false
    | Some _ -> true
    | None -> (
        match suffixed_sort scope spelling with
        | Some (Suffixed_sort _) -> true
        | Some Ambiguous_sort -> false
        | None -> fail e token ("not in scope: " ^ spelling))
  in
  let rec expression bound (expr : Parse.expr) =
    Core.tick e.core;
    match expr.form with
    | Parse.Ident when expr.first = expr.last ->
        let spelling = text e expr.first in
        lookup ctx spelling >= 0
        || List.mem spelling bound
        || scoped e.scope expr.first spelling
    | Parse.Ident -> (
        match qualifier e expr with
        | Some scope -> scoped scope expr.first (text e expr.last)
        | None ->
            fail e expr.first ("not in scope: " ^ Parse.name_text e.tokens expr)
        )
    | Parse.Literal | Parse.Float | Parse.Question | Parse.Underscore
    | Parse.Absurd_lambda _ ->
        true
    | Parse.Paren inner
    | Parse.Braces inner
    | Parse.Double_braces inner
    | Parse.Named (_, inner) ->
        expression bound inner
    | Parse.Raw_app _ -> tree bound (tree_of e ctx expr)
    | Parse.Arrow (domain, codomain) | Parse.Erased_arrow (_, domain, codomain)
      ->
        expression bound domain && expression bound codomain
    | Parse.Lambda (bindings, body) | Parse.Pi (bindings, body) ->
        binders bound bindings body
    | Parse.Record_expr fields -> values bound fields
    | Parse.Record_update (record, fields) ->
        expression bound record && values bound fields
    | Parse.Ext_lambda _ | Parse.Let _ | Parse.Dot _ | Parse.As _ | Parse.Absurd
    | Parse.Record_from_modules _ | Parse.Ellipsis | Parse.Idiom _
    | Parse.Equal _ | Parse.Quote | Parse.Do _ | Parse.Do_continuation _
    | Parse.Generated _ ->
        false
  and values bound fields =
    List.for_all (fun (_, value) -> expression bound value) fields
  and binders bound (bindings : Parse.binding list) body =
    match bindings with
    | [] -> expression bound body
    | binding :: rest ->
        Option.is_none binding.pattern
        && Option.is_none binding.tactic
        && Option.is_none binding.local
        && Option.fold ~none:true ~some:(expression bound) binding.type_
        && binders (List.map (text e) binding.names @ bound) rest body
  and tree bound = function
    | Mixfix.Leaf atom -> expression bound atom
    | Mixfix.Apply (head, arguments) ->
        tree bound head && List.for_all (tree bound) arguments
    | Mixfix.Operator (_, _, arguments)
    | Mixfix.Section (_, _, _, arguments)
    | Mixfix.Section_ends (_, _, _, arguments)
    | Mixfix.Section_holes (_, _, _, arguments) ->
        List.for_all (tree bound) arguments
    | Mixfix.Section_operand _ -> true
  in
  expression bound expr

type indexed_record_field = {
  name_token : int;
  value : Parse.expr;
  (* Later assignments to the same field, last first. *)
  mutable later : (int * Parse.expr) list;
  mutable used : bool;
}

type written_index =
  | Short_fields of (int * Parse.expr) list ref
  | Indexed_fields of indexed_record_field Scope.Names.t

(* Agda checks the first assignment to a field and reports the later ones
   with DuplicateFields, after it has scope checked them. *)
type written_record_fields = {
  index : written_index;
  mutable repeated : (int * Parse.expr) list;
}

let index_record_fields e fields =
  let index =
    if List.length fields < 32 then Short_fields (ref fields)
    else
      let add index (name_token, value) =
        Core.tick e.core;
        let spelling = text e name_token in
        match Scope.Names.find_opt spelling index with
        | Some field ->
            field.later <- (name_token, value) :: field.later;
            index
        | None ->
            Scope.Names.add spelling
              { name_token; value; later = []; used = false }
              index
      in
      Indexed_fields (List.fold_left add (Scope.no_names ()) fields)
  in
  { index; repeated = [] }

let consume_record_field e fields spelling =
  match fields.index with
  | Short_fields remaining -> (
      match
        List.partition
          (fun (token, _) -> Lex.matches e.tokens token spelling)
          !remaining
      with
      | [], _ -> None
      | (_, value) :: later, rest ->
          remaining := rest;
          fields.repeated <- List.rev_append later fields.repeated;
          Some (Written_field value))
  | Indexed_fields index -> (
      match Scope.Names.find_opt spelling index with
      | None -> None
      | Some field ->
          field.used <- true;
          fields.repeated <- field.later @ fields.repeated;
          Some (Written_field field.value))

(* The assignments to fields that the record does not have, in source order,
   with each later assignment to one of them. *)
let unknown_record_fields e fields =
  match fields.index with
  | Short_fields remaining -> !remaining
  | Indexed_fields index ->
      Scope.Names.fold
        (fun _ field unknown ->
          Core.tick e.core;
          if field.used then unknown
          else ((field.name_token, field.value) :: field.later) @ unknown)
        index []
      |> List.sort (fun (left, _) (right, _) -> Int.compare left right)

let field_list e tokens =
  let names =
    List.fold_left
      (fun names token ->
        let name = text e token in
        if List.mem name names then names else name :: names)
      [] tokens
  in
  (match names with [ _ ] -> "field " | _ -> "fields ")
  ^ String.concat ", " (List.rev names)

(* Agda ignores the repeated and unknown assignments of a record expression
   once they are scope checked, and warns about them. [missing] are the
   fields that neither the expression nor a module gives. *)
let check_unused_record_fields e ctx (expr : Parse.expr) fields ~record ~missing
    =
  let unknown = unknown_record_fields e fields in
  let repeated =
    List.sort
      (fun (left, _) (right, _) -> Int.compare left right)
      fields.repeated
  in
  List.iter
    (fun (token, value) ->
      if not (scope_only e ctx [] value) then
        unsupported e token "an ignored record field value of this form")
    (repeated @ unknown);
  if repeated <> [] then
    warn e expr.first DuplicateFields
      ("Duplicate " ^ field_list e (List.map fst repeated) ^ " in record");
  if unknown <> [] then
    warn e expr.first TooManyFields
      ("The record type " ^ record ^ " does not have the "
      ^ field_list e (List.map fst unknown)
      ^
      match missing with
      | [] -> ""
      | [ field ] -> " but it would have the field " ^ field
      | fields -> " but it would have the fields " ^ String.concat ", " fields)

(* A record expression, checked field by field in declaration order.
   Explicit assignments take precedence over fields supplied by a module. *)
let check_record ?inherit_field ~check ~check_member e ctx (expr : Parse.expr)
    fields modules expected =
  let module_field name =
    let rec find found = function
      | [] -> found
      | (token, scope) :: rest -> (
          Core.tick e.core;
          match Scope.find scope name with
          | None | Some { entity = Ambiguous _ | Constructors (_ :: _ :: _); _ }
            ->
              find found rest
          | Some { entity; _ } -> (
              match found with
              | None -> find (Some (Module_field (token, entity))) rest
              | Some _ ->
                  fail e token ("ambiguous record field from modules: " ^ name))
          )
    in
    find None modules
  in
  let check_field domain = function
    | Written_field value -> check e ctx value domain
    | Module_field (token, member) -> check_member e ctx token member domain
  in
  let missing_field (binder : binder) closure projection domain =
    match (inherit_field, binder.visibility) with
    | Some inherited, Explicit -> inherited projection domain
    | _, Instance -> Instances.resolve_binder e ctx expr.first binder domain
    | _ ->
        (* A field's tactic solves it, as for an omitted argument. *)
        Core.set_origin e.core expr.first;
        omitted_meta e ctx expr.first binder closure domain
  in
  match Core.force e.core expected with
  | VDef (data, spine) -> (
      match datatype_of e data with
      | Some { record = true; _ } when (Core.global e.core data).sealed ->
          fail e expr.first
            (Printf.sprintf
               "Constructor of %s is abstract, thus, not in scope here"
               (Core.short_name (Core.global e.core data).name))
      | Some ({ record = true; _ } as info) ->
          let constructor = info.constructors.(0) in
          if e.compile_time = 0 && Ids.mem e.session.erased constructor then
            fail e expr.first
              "[RecordIsErased] A record expression corresponding to an erased \
               record constructor must only be used in erased settings";
          let parameters = take info.parameters (arguments_of_spine spine) in
          let type_ =
            ref
              (List.fold_left (instantiate_pi e)
                 (Core.global e.core constructor).type_value parameters)
          in
          let term = ref (Con constructor) in
          let fields = index_record_fields e fields in
          let missing = ref [] in
          Array.iter
            (fun projection ->
              let name = Core.short_name (Core.global e.core projection).name in
              let value =
                match consume_record_field e fields name with
                | Some _ as written -> written
                | None -> module_field name
              in
              if Option.is_none value then missing := name :: !missing;
              match (Core.force e.core !type_, value) with
              | VPi (binder, domain, closure), value when binder.irrelevant ->
                  (match value with
                  | Some value ->
                      e.erasing <- e.erasing + 1;
                      ignore (check_field domain value);
                      e.erasing <- e.erasing - 1
                  | None when Option.is_some inherit_field ->
                      ignore (missing_field binder closure projection domain)
                  | None ->
                      (* An omitted irrelevant field still needs evidence. *)
                      ignore
                        (irrelevant_meta e ctx expr.first ~erased:binder.erased
                           domain));
                  term := App (!term, Def Core.erased);
                  type_ :=
                    Core.instantiate e.core closure (VDef (Core.erased, []))
              | VPi (binder, domain, closure), value ->
                  let checked =
                    match value with
                    | Some value -> check_field domain value
                    | None -> missing_field binder closure projection domain
                  in
                  term := App (!term, checked);
                  type_ := Core.instantiate e.core closure (eval e ctx checked)
              | _ -> raise (Internal "record constructor arity"))
            info.projections;
          check_unused_record_fields e ctx expr fields
            ~record:(Core.short_name (Core.global e.core data).name)
            ~missing:(List.rev !missing);
          !term
      | _ -> fail e expr.first (show e ctx expected ^ " is not a record type"))
  | other -> fail e expr.first (show e ctx other ^ " is not a record type")

(* A sort name applied to a level. [check] checks the level. *)
let sort_application ~check e ctx token universe arguments =
  match (universe, arguments) with
  | Set_name, [] ->
      (Sort (Universe (Def Core.level_zero)), VSort (VUniverse (closed_level 1)))
  | Prop_name, [] ->
      require_prop e token;
      ( Sort (Proposition (Def Core.level_zero)),
        VSort (VUniverse (closed_level 1)) )
  | Omega_name, [] -> (Sort (Omega 0), VSort (VOmega 1))
  | Level_universe_name, [] ->
      (Sort Level_universe, VSort (VUniverse (closed_level 1)))
  | Level_universe_name, _ -> fail e token "LevelUniv takes no arguments"
  | Interval_universe_name, [] ->
      (Sort Interval_universe, VSort (VStrict (closed_level 1)))
  | Strict_name, [] ->
      require_two_level e token;
      (Sort (Strict (Def Core.level_zero)), VSort (VStrict (closed_level 1)))
  | Strict_omega_name, [] ->
      require_two_level e token;
      (Sort (Strict_omega 0), VSort (VStrict_omega 1))
  | Prop_omega_name, [] ->
      require_prop e token;
      (Sort (Proposition_omega 0), VSort (VOmega 1))
  | ( (Set_name | Prop_name | Strict_name),
      [ { arg_visibility = Explicit; arg_tree; arg_checker; _ } ] ) ->
      if universe = Prop_name then require_prop e token;
      if universe = Strict_name then require_two_level e token;
      if not (Options.universe_polymorphism e.options) then
        fail e token
          "Universe polymorphism is disabled (use option \
           --universe-polymorphism to allow level arguments to sorts)";
      let level_type = VDef (Core.level_type, []) in
      let level =
        match arg_checker with
        | Some checker -> checker ctx level_type
        | None -> check e ctx arg_tree level_type
      in
      let successor = Core.level_successor e.core (eval e ctx level) in
      if universe = Strict_name then
        (Sort (Strict level), VSort (VStrict successor))
      else if universe = Set_name then
        (Sort (Universe level), VSort (VUniverse successor))
      else (Sort (Proposition level), VSort (VUniverse successor))
  | _ -> fail e token "a sort takes at most one explicit level argument"
