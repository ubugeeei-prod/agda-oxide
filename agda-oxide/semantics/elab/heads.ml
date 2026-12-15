type head =
  | Head_term of Core.term * Core.value
  | Head_constructors of int list * int
  | Head_sort of Session.universe
  | Head_synonym of Session.synonym * int
  | Head_projections of Session.entity list

let global_reference = Session.global_reference

(* Upstream refuses to form a sort in Prop without the option, even when
   Agda.Primitive brings the name into scope. *)
let require_prop e token =
  if not (Options.prop e.Session.options) then
    Session.fail e token "Prop is disabled: it needs the --prop option"

(* A variable whose type is in Prop is irrelevant, but every position that
   accepts it is in Prop too: whatever is built from it is a proof. *)
let relevant_use ?parameter e ctx token index =
  let binder : Core.binder = List.nth ctx.Context.binders index in
  let name () =
    let name = List.nth ctx.names index in
    if name <> "" then name
    else match parameter with Some name -> name | None -> Session.text e token
  in
  if
    e.Session.erasing = 0 && binder.Core.irrelevant
    && not (Session.proposition e ctx (List.nth ctx.types index))
  then
    Session.fail e token
      (Printf.sprintf
         "%s is irrelevant, so it cannot be used in a relevant position"
         (name ()))
  else if e.compile_time = 0 && binder.erased then
    Session.fail e token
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
        Parse.name_text e.Session.tokens
          { first = token; last; form = Parse.Ident }
    | None -> Session.text e token
  in
  Session.fail e token
    (Printf.sprintf
       "[DefinitionIsErased] Identifier %s is declared erased, so it cannot be \
        used here"
       name)

let erased_use ?last e token id =
  (* The same checked Glue interface can be imported by both cubical
     modes. Its primitives are erased only in the erased consumer. *)
  if
    e.Session.compile_time = 0
    && (Session.Ids.mem e.session.erased id
       || Options.cubical e.options = `Erased
          &&
          match (Core.global e.core id).Core.definition with
          | Core.Primitive
              (Core.Kan ((Core.Glue_type _ | Core.Glue _ | Core.Unglue _), _))
            ->
              true
          | _ -> false)
  then fail_erased_use ?last e token

let check_alias_use ?last e token = function
  | Session.Erased_alias _ when e.Session.compile_time = 0 ->
      fail_erased_use ?last e token
  | _ -> ()

(* The global that [quote name] denotes, as Agda's [quote] resolves it: a
   defined name or an unambiguous constructor, never a bound variable. *)
let rec quoted_name e ctx (name : Parse.expr) =
  match name.form with
  | Parse.Paren inner -> quoted_name e ctx inner
  | Parse.Ident -> (
      let variable () =
        Session.fail e name.first
          ("quote: " ^ Session.text e name.first
         ^ " is a variable, not a defined name")
      in
      if
        name.first = name.last
        && Context.lookup ctx (Session.text e name.first) >= 0
      then variable ();
      match Session.find_entry e name with
      | Some entry -> (
          match Session.entry_names entry with
          | [ quoted ] ->
              let id = Core.name_target quoted in
              if Session.Ids.mem e.Session.session.let_values id then
                variable ();
              Session.warn_named_use e name.first id;
              quoted
          | [] -> (
              match entry.entity with
              | Session.Ambiguous candidates ->
                  Session.ambiguous e name.first candidates
              | _ -> Session.fail e name.first "quote needs a defined name")
          | _ ->
              Session.fail e name.first
                ("quote: ambiguous name " ^ Session.text e name.last))
      | None ->
          Session.fail e name.first ("not in scope: " ^ Session.text e name.last)
      )
  | _ -> Session.fail e name.first "quote needs a defined name"

let name_literal e ctx token name =
  match Session.builtin e "QNAME" with
  | Some type_ -> (Core.Name (quoted_name e ctx name), Core.VDef (type_, []))
  | None ->
      Session.fail e token
        "quote needs the QNAME builtin (Agda.Builtin.Reflection)"

let head_of_local e ctx token index =
  relevant_use e ctx token index;
  Head_term (Core.Var index, List.nth ctx.Context.types index)

(* Check the option at the use site, including for imported records. The
   enabled projection is itself an irrelevant definition. *)
let irrelevant_projection e token =
  if not (Options.irrelevant_projections e.Session.options) then
    Session.fail e token
      "the projection of an irrelevant field cannot be used: match on the \
       record's constructor instead";
  if e.erasing = 0 && not e.irrelevant_body then
    Session.fail e token
      ("[DefinitionIsIrrelevant] " ^ Session.text e token
     ^ " is declared irrelevant, so it cannot be used here")

(* The macro that [atom] names, if it names one that no variable hides. *)
let macro_entity e ctx (atom : Parse.expr) =
  match atom.form with
  | Parse.Ident
    when atom.first <> atom.last
         || Context.lookup ctx (Session.text e atom.first) < 0 -> (
      match Session.find_entity e atom with
      | Some (Session.Global { id; _ } as entity)
        when Session.Ids.mem e.Session.session.macros id ->
          Some entity
      | _ -> None)
  | _ -> None

(* Where a constructor that a module application copies is written, the
   copies it can stand for. Agda rejects two copies of one constructor
   ([CantResolveOverloadedConstructorsTargetingSameDatatype]). *)
let remember_fixed_constructors e token uses =
  if List.exists (fun use -> use.Session.fixed <> None) uses then (
    let rec repeated = function
      | [] -> false
      | use :: rest ->
          List.exists
            (fun other -> other.Session.constructor = use.Session.constructor)
            rest
          || repeated rest
    in
    if repeated uses then
      Session.fail e token
        "cannot resolve overloaded constructors targeting the same datatype";
    Hashtbl.replace e.Session.fixed_constructors token uses)

let rec head_of_entity ?last e ctx token entity =
  Session.note_entity e (Option.value last ~default:token) entity;
  match entity with
  | Session.Erased_alias original as alias ->
      check_alias_use ?last e token alias;
      head_of_entity ?last e ctx token original
  | Session.Global { id; prefix; _ } ->
      erased_use ?last e token id;
      if Session.Ids.mem e.Session.session.irrelevant id then
        if Session.Ids.mem e.session.field_names id then
          irrelevant_projection e token
        else if
          match Session.Ids.find_opt e.session.irrelevant_lambda id with
          | None -> e.erasing = 0 && not e.irrelevant_body
          (* An enclosing dotted argument cannot grant permission to use
             a variable introduced inside it. A deeper dotted argument can. *)
          | Some depth -> e.erasing <= depth && id >= e.captured_patterns
        then
          Session.fail e token
            (Printf.sprintf
               "%s is declared irrelevant, so it cannot be used here"
               (Session.text e token));
      let term, type_ = global_reference e ctx id prefix in
      Head_term (term, type_)
  | Session.Constructors uses -> (
      (* The constructors of an abstract datatype are not in scope outside
         the abstract definitions that see it. *)
      let hidden { Session.constructor; _ } =
        (Core.global e.core (Session.constructor_of e constructor).Core.datatype)
          .Core.sealed
      in
      let visible = List.filter (fun use -> not (hidden use)) uses in
      List.iter
        (fun use -> erased_use ?last e token use.Session.constructor)
        visible;
      match visible with
      | [] ->
          Session.fail e token
            (Printf.sprintf
               "Constructor %s is abstract, thus, not in scope here"
               (Session.text e token))
      | visible ->
          remember_fixed_constructors e token visible;
          Head_constructors (Session.constructor_ids visible, token))
  | Session.Sort_name universe -> Head_sort universe
  | Session.Generalizable index -> (
      match e.generalizing with
      | Some _ ->
          if
            e.session.generalizables.(index).Session.variable_binder.irrelevant
            && e.erasing = 0 && not e.irrelevant_body
          then
            Session.fail e token
              ("[DefinitionIsIrrelevant] " ^ Session.text e token
             ^ " is declared irrelevant, so it cannot be used here");
          let meta, type_ = e.hooks.generalize e index in
          Head_term (Session.quote e ctx meta, type_)
      | None ->
          Session.fail e token
            "a generalizable variable can only be used in a type signature")
  | Session.Notation _ ->
      Session.fail e token "a notation can only be used with all of its parts"
  | Session.Synonym candidates ->
      Head_synonym (Synonyms.resolve e token candidates, token)
  | Session.Ambiguous candidates as entity -> (
      match Session.field_candidates e entity with
      | Some candidates -> Head_projections candidates
      | None -> Session.ambiguous e token candidates)

let head_of_use ?last e ctx token entity =
  Session.warn_entity_use e token entity;
  head_of_entity ?last e ctx token entity

let require_two_level e token =
  if not (Options.two_level e.Session.options) then
    Session.fail e token
      "Universe SSet is disabled (use option --two-level to enable SSet)"

let fixed_sort e token universe level =
  if level > Session.max_sort_suffix then
    Session.unsupported e token
      ("universe level above " ^ string_of_int Session.max_sort_suffix);
  match universe with
  | Session.Set_name ->
      Head_term
        ( Core.Sort (Core.Universe (Operators.closed_level_term level)),
          Core.VSort (Core.VUniverse (Operators.closed_level (level + 1))) )
  | Session.Prop_name ->
      require_prop e token;
      Head_term
        ( Core.Sort (Core.Proposition (Operators.closed_level_term level)),
          Core.VSort (Core.VUniverse (Operators.closed_level (level + 1))) )
  | Session.Omega_name ->
      Head_term
        (Core.Sort (Core.Omega level), Core.VSort (Core.VOmega (level + 1)))
  | Session.Prop_omega_name ->
      require_prop e token;
      Head_term
        ( Core.Sort (Core.Proposition_omega level),
          Core.VSort (Core.VOmega (level + 1)) )
  | Session.Strict_name ->
      require_two_level e token;
      Head_term
        ( Core.Sort (Core.Strict (Operators.closed_level_term level)),
          Core.VSort (Core.VStrict (Operators.closed_level (level + 1))) )
  | Session.Strict_omega_name ->
      require_two_level e token;
      Head_term
        ( Core.Sort (Core.Strict_omega level),
          Core.VSort (Core.VStrict_omega (level + 1)) )
  | Session.Level_universe_name | Session.Interval_universe_name ->
      raise (Core.Internal "suffix on a special sort")

let scoped_head ?last e ctx scope token name =
  let exact = Scope.find scope name in
  match Session.suffixed_sort scope name with
  | None -> (
      match exact with
      | Some entry ->
          Some
            (head_of_use ?last e ctx token
               (Operators.selected_infix e token entry))
      | None -> None)
  | Some (Session.Suffixed_sort (universe, level)) when Option.is_none exact ->
      Some (fixed_sort e token universe level)
  | Some _ -> Session.fail e token ("ambiguous name: " ^ name)

let head_of_name e ctx token name =
  let index = Context.lookup ctx name in
  if index >= 0 then (
    if Session.navigating e then
      Session.note e ~first:token ~last:token
        (Resolutions.Local
           {
             name;
             level = ctx.Context.level;
             binders = ctx.binders;
             type_ = List.nth ctx.types index;
           });
    head_of_local e ctx token index)
  else
    match scoped_head e ctx e.Session.scope token name with
    | Some head -> head
    | None -> Session.fail e token ("not in scope: " ^ name)

let head_of_atom e ctx (atom : Parse.expr) =
  match atom.form with
  | Parse.Ident when atom.first = atom.last ->
      Some (head_of_name e ctx atom.first (Session.text e atom.first))
  | Parse.Ident -> (
      Session.note_components e atom;
      let head =
        match Session.qualifier e atom with
        | Some scope ->
            scoped_head ~last:atom.last e ctx scope atom.first
              (Session.text e atom.last)
        | None -> None
      in
      match head with
      | Some _ -> head
      | None ->
          Session.fail e atom.first
            ("not in scope: " ^ Parse.name_text e.Session.tokens atom))
  | _ -> None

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
          let term, type_ = global_reference e ctx copy prefix in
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
  erased_use e token projection;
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
        irrelevant_projection e token;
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

(* An argument of an application that is being checked against a type: one
   that is already a term, or one that waits to be checked against the
   domain it was matched with. *)
type operand =
  | Ready of Core.term
  | Waiting of Operators.argument * Core.value * bool * bool
      (** the domain, irrelevance, and erasure *)
  | Constrained of Operators.argument * Core.value * Core.value
      (** the domain and placeholder *)
  | Erased_instance of int * Core.binder * Core.value * Core.term
      (** the call site, instance domain, and evidence metavariable *)

type prepared_operands =
  | End
  | Prepared of {
      operand : operand @@ global;
      mutable delayed : bool;
      mutable checked : Core.term or_null;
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
    (arguments : Operators.argument list) expected =
  (* A function written out whose argument type is not known yet has
     nothing to check its body against: [λ v → v refl] cannot tell whether
     [v] takes a hidden argument first. The other arguments may settle
     that, so such a function waits for them. *)
  let rec unknown_domain level type_ =
    match Core.force e.Session.core type_ with
    | Core.VFlex _ -> true
    | Core.VPi (binder, domain, closure) ->
        if binder.Core.visibility = Core.Explicit then
          match Core.force e.core domain with
          | Core.VFlex _ -> true
          | _ -> false
        else
          unknown_domain (level + 1)
            (Core.instantiate e.core closure (Core.VRigid (level, [])))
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
    | Core.VFlex _ -> true
    | Core.VPi (binder, _, closure) -> (
        let result =
          Core.instantiate e.core closure (Core.VRigid (level, []))
        in
        if through_explicit || binder.Core.visibility <> Core.Explicit then
          unknown_result ~through_explicit (level + 1) result
        else
          match Core.force e.core result with
          | Core.VFlex _ -> true
          | _ -> false)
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
    | Core.Meta _ -> true
    | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        false
    | Core.Lam (_, body) | Core.Proj (body, _, _) -> has_meta body
    | Core.Pi (_, domain, body) | Core.App (domain, body) ->
        has_meta domain || has_meta body
    | Core.Sort
        (Core.Universe level | Core.Proposition level | Core.Strict level) ->
        has_meta level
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
      when expr.first <> expr.last
           || Context.lookup ctx (Session.text e expr.first) < 0 ->
        Session.find_entity e expr
    | _ -> None
  in
  let overloaded_field = function
    | Some (Session.Ambiguous _ as entity) ->
        Option.is_some (Session.field_candidates e entity)
    | _ -> false
  in
  (* Expanding a pattern synonym builds checked operands with callbacks.
     An overloaded constructor cannot retain those for a postponed check.
     Delay the written synonym instead, before expansion. *)
  let overloaded_synonym = function
    | Some
        (Session.Synonym
          [ { Session.stands_for = Session.P_con (_ :: _ :: _, _, _); _ } ])
    | Some (Session.Synonym (_ :: _ :: _)) ->
        true
    | _ -> false
  in
  let rec needs_operand_type (atom : Parse.expr) =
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
        first = last
        && String.equal (Session.text e first) (Session.text e name)
    | _ -> false
  in
  let needs_hidden_domain tree domain =
    match tree with
    | Mixfix.Leaf atom when hidden_application atom -> (
        match Core.force e.core domain with
        | Core.VPi ({ Core.visibility = Core.Explicit; _ }, input, _) -> (
            match Core.force e.core input with
            | Core.VFlex _ -> true
            | _ -> false)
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
    (* A pattern binder projects its fields just like a clause. Let the
       target fix the carrier before inferring families from those fields. *)
    | Mixfix.Leaf
        {
          Parse.form =
            Parse.Lambda
              ( { pattern = Some _; visibility = Explicit; type_ = None; _ } :: _,
                _ );
          _;
        } ->
        `Clauses
    | Mixfix.Leaf { Parse.form = Parse.Lambda (_, body); _ }
      when clause_lambda body ->
        `Clauses
    | Mixfix.Leaf { Parse.form = Parse.Ext_lambda _ | Parse.Absurd_lambda _; _ }
      ->
        `Clauses
    | Mixfix.Leaf { Parse.form = Parse.Paren inner; _ } ->
        Core.tick e.core;
        operand_kind (Operators.tree_of e ctx inner)
    | _ -> `Other
  in
  (* In path induction the motive can return a function with hidden
     binders. Compare the result before inserting the base case's
     implicit arguments, so they can refer to those binders. *)
  let delayed_base tree domain =
    let rec hidden_result = function
      | Core.Pi (binder, _, body) ->
          Core.tick e.core;
          binder.Core.visibility = Core.Implicit
          || (binder.visibility = Core.Explicit && hidden_result body)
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
          | Some (Session.Global { id; _ }) -> (
              match (Core.global e.core id).Core.type_ with
              | Core.Pi ({ Core.visibility = Core.Implicit; _ }, _, _) -> true
              | _ -> false)
          | _ -> false)
      | _ -> false
    in
    match (domain, expected) with
    | Core.VFlex _, Core.VPi ({ Core.visibility = Core.Explicit; _ }, _, closure)
      when Options.cubical e.options <> `None && hidden_result closure.Core.body
      -> (
        match Core.force e.core domain with
        | Core.VFlex (_, _ :: _) -> (
            (* A partially applied base can still take implicit arguments.
               Nested eliminators need the outer motive for the same reason. *)
            match tree with
            | Mixfix.Leaf atom -> base atom
            | Mixfix.Apply _ | Mixfix.Operator _ -> true
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  (* In [f <$> xs ⊛ ys], [ys] can supply the domain of the function
     inside the first operand. Check it before matching on an argument
     with a still unknown type in the body of [f]. *)
  let wrapped_function = function
    | Core.VDef (_, Core.EApp payload :: _) -> (
        match payload.Core.operand_raw with
        | Core.VPi ({ visibility = Core.Explicit; _ }, input, _) -> (
            match Core.force e.core input with
            | Core.VFlex _ -> true
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  (* A section binds the open operand like a lambda. For example the
     eliminator's result in [[ inj₁ ∘_ , inj₂ ∘_ ]] can tell us that
     both missing operands start with implicit binders. *)
  let waits = function
    | Waiting
        ( { Operators.arg_tree = Mixfix.Operator _; arg_checker = None; _ },
          domain,
          false,
          false )
      when wrapped_function domain ->
        true
    | Constrained _ | Erased_instance _ -> true
    | Waiting
        ( {
            Operators.arg_tree =
              ( Mixfix.Section _ | Mixfix.Section_ends _ | Mixfix.Section_holes _
              | Mixfix.Leaf { form = Parse.Paren _; _ } ) as tree;
            Operators.arg_binders = [];
            Operators.arg_checker = None;
            _;
          },
          domain,
          _,
          _ )
      when unknown_domain ctx.Context.level domain
           && operand_kind tree = `Section ->
        true
    | Waiting
        ( {
            Operators.arg_tree;
            Operators.arg_binders = [];
            Operators.arg_checker = None;
            _;
          },
          domain,
          _,
          _ )
      when delayed_base arg_tree domain ->
        true
    | Waiting
        ( {
            Operators.arg_tree = Mixfix.Leaf atom;
            Operators.arg_checker = None;
            _;
          },
          domain,
          _,
          _ ) ->
        (* In [{x y : ?A} → f x ≡ f y → x ≡ y], a written lambda
           needs the hidden domain too. Its result may determine ?A as
           an eta record before the body compares x and y. *)
        written_function atom
        && (unknown_domain ctx.level domain
           ||
           match Core.force e.core domain with
           | Core.VPi ({ Core.visibility = Core.Implicit; _ }, input, _) -> (
               match Core.force e.core input with
               | Core.VFlex _ -> true
               | _ -> false)
           | _ -> false)
        || (match domain with
           | Core.VPi _ | Core.VFlex _ ->
               unknown_domain ctx.level domain && needs_operand_type atom
           | _ -> false)
        || (applied_lambda atom
           &&
           match Core.force e.core domain with
           | Core.VPi _ -> unknown_domain ctx.level domain
           | _ -> false)
        || clause_lambda atom
           && (unknown_domain ctx.level domain
              || unknown_result ~through_explicit:false ctx.level domain
              || has_meta (Session.quote e ctx domain))
        || contains_clause atom
           && unknown_result ~through_explicit:true ctx.level domain
        || (absurd_function atom && has_meta (Session.quote e ctx domain))
    | Waiting
        ({ Operators.arg_tree; Operators.arg_checker = None; _ }, domain, _, _)
      ->
        clausal_operand arg_tree
        && unknown_result ~through_explicit:true ctx.level domain
    | Waiting
        ( { Operators.arg_binders = _ :: _; Operators.arg_checker = Some _; _ },
          domain,
          _,
          _ ) ->
        unknown_domain ctx.level domain
    | _ -> false
  in
  let checked operand =
    match operand with
    | Ready argument -> argument
    | Erased_instance (token, binder, domain, meta) ->
        ignore (Instances.resolve_binder ~meta e ctx token binder domain);
        Core.App (Core.Def Core.erased, meta)
    | Waiting (argument, domain, true, erased) ->
        e.erasing <- e.erasing + 1;
        let proof =
          Session.erased_position e erased (fun () ->
              check e ctx argument domain)
        in
        e.erasing <- e.erasing - 1;
        Core.App (Core.Def Core.erased, proof)
    | Waiting (argument, domain, false, erased) ->
        Session.erased_position e erased (fun () -> check e ctx argument domain)
    | Constrained (argument, domain, placeholder) -> (
        let term = check e ctx argument domain in
        let token = Operators.tree_token e argument.Operators.arg_tree in
        Core.set_origin e.core token;
        match
          Core.equate e.core ctx.level placeholder (Session.eval e ctx term)
        with
        | () -> term
        | exception Core.Mismatch ->
            Session.fail e token
              "constructor conflicts with the expected result")
  in
  (* When a preceding map still has a placeholder, checking its inverse
     law eagerly can postpone the equation between the two endpoints
     without their common type. At a singleton record that loses eta
     for the projected fields. Let the map settle before the lambda. *)
  let singleton_lambda = function
    | Waiting
        ( { Operators.arg_tree = Mixfix.Leaf atom; arg_checker = None; _ },
          domain,
          false,
          false )
      when written_function atom -> (
        match Core.force e.core domain with
        | Core.VPi ({ Core.visibility = Core.Explicit; _ }, input, _) ->
            Core.eta_unit_type e.core ctx.level input
        | _ -> false)
    | _ -> false
  in
  let rec mark_delayed constrained (operands @ local) =
    match operands with
    | End -> ()
    | Prepared entry ->
        entry.delayed <-
          waits entry.operand || (constrained && singleton_lambda entry.operand);
        let constrained =
          match entry.operand with Constrained _ -> true | _ -> constrained
        in
        mark_delayed constrained entry.rest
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
    mark_delayed false prepared;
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
        finish (Core.App (term, argument)) entry.rest
  in
  let rec has_delayed_clauses (operands @ local) =
    match operands with
    | End -> false
    | Prepared entry ->
        (entry.delayed
        &&
        match entry.operand with
        | Waiting (argument, _, _, _) ->
            clausal_operand argument.Operators.arg_tree
        | _ -> false)
        || has_delayed_clauses entry.rest
  in
  (* In a right-associated chain [X ⟨ p ⟩ Y ⟨ q ⟩ rest], the next
     application supplies the intermediate type Y explicitly. Check that
     suffix before inferring Y from a dependent pair inside p. *)
  let chain =
    match (term, arguments) with
    | ( Core.Def id,
        [
          _;
          _;
          { Operators.arg_tree = Mixfix.Operator (name, _, [ _; _; _ ]); _ };
        ] ) ->
        String.equal (Core.short_name (Core.global e.core id).Core.name) name
    | _ -> false
  in
  (* A bare polymorphic step needs its hidden parameters inferred.
     A written application can already determine the intermediate
     universe from its own arguments. Leave it in source order. *)
  let implicit_step argument =
    match argument with
    | {
     Operators.arg_tree = Mixfix.Leaf ({ form = Parse.Ident; _ } as atom);
     Operators.arg_binders = [];
     Operators.arg_checker = None;
     _;
    } -> (
        match operand_entity atom with
        | Some (Session.Global { id; _ }) -> (
            match (Core.global e.core id).Core.type_ with
            | Core.Pi ({ Core.visibility = Core.Implicit; _ }, _, _) -> true
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  let rec build term = function
    (* In [map f g x], let x supply the two unresolved domains before
       a partial function specializes either domain from the goal. *)
    | (Waiting
         (_, Core.VDef (source, Core.EApp b :: Core.EApp a :: _), false, false)
       as last)
      :: (Waiting
            (_, Core.VPi ({ visibility = Core.Explicit; _ }, y, _), false, false)
          as second)
      :: (Waiting
            (_, Core.VPi ({ visibility = Core.Explicit; _ }, x, _), false, false)
          as first)
      :: earlier
      when (match Core.force e.core expected with
           | Core.VDef (target, _) when target = source ->
               let supplied input field =
                 match Core.force e.core input with
                 | Core.VFlex _ ->
                     Core.convertible e.core ctx.level input
                       (Core.force_operand e.Session.core field)
                 | _ -> false
               in
               supplied x a && supplied y b
           | _ -> false)
           && List.for_all (function Ready _ -> true | _ -> false) earlier ->
        let term = build term earlier in
        let arg = checked last in
        let left = checked first in
        let right = checked second in
        Core.App (Core.App (Core.App (term, left), right), arg)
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
        Core.App (Core.App (term, checked step), suffix)
    | [ operand ] ->
        (* Classification may force a type even without another operand. *)
        ignore (waits operand);
        Core.App (term, checked operand)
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
    let hole = Core.Def Core.erased in
    let applied = check_implicit e ctx token hole type_ expected in
    (* The comparison can give a blocked family its head. Retry its earlier
       equations before checking the operand that needs the family. *)
    if Core.postponed e.core <> [] && has_delayed_clauses prepared then
      Metas.finish_declaration ~defer:true e (Core.meta_count e.core);
    let rec hidden term arguments =
      if term == hole then arguments
      else
        match term with
        | Core.App (fn, argument) -> hidden fn (argument :: arguments)
        | _ -> raise (Core.Internal "implicit arguments")
    in
    List.fold_left
      (fun term argument -> Core.App (term, argument))
      (finish term prepared) (hidden applied [])
  in
  (* [r .π] is a projection, not an operand. *)
  let operand (argument : Operators.argument) =
    match argument.Operators.arg_tree with
    | Mixfix.Leaf { form = Parse.Dot _; _ } -> false
    | _ -> true
  in
  (* Whether the rest of the type depends on the argument. An occurrence
     among the arguments of a metavariable may be gone once it is solved, as
     the level of a datatype in the result is; then the value decides. *)
  let uses = Core.telescope_uses type_ arguments in
  let depends binder domain (closure : Core.closure) =
    let semantic () =
      Session.mentions e
        (Session.bind e ctx "" binder domain)
        ctx.level
        (Core.instantiate e.core closure (Core.VRigid (ctx.level, [])))
    in
    match Core.indexed_occurrence uses closure.Core.body with
    | Core.Absent -> false
    | Core.Rigid_use -> true
    | Core.Under_meta -> semantic ()
    | Core.Unindexed ->
        Core.free_in 0 closure.body
        && (Core.free_rigidly 0 closure.body || semantic ())
  in
  let is_overloaded = function
    | Some (Session.Constructors (_ :: _ :: _)) -> true
    | _ -> false
  in
  let rec overloaded ~bare ~synonym = function
    | Mixfix.Section_operand _ -> false
    | Mixfix.Apply (head, _) -> overloaded ~bare:true ~synonym:false head
    | Mixfix.Operator (name, origin, _)
    | Mixfix.Section (_, name, origin, _)
    | Mixfix.Section_ends (name, origin, _, _)
    | Mixfix.Section_holes (name, origin, _, _) ->
        let scope =
          if Operators.qualified_operator origin then Session.qualifier e origin
          else if Context.lookup ctx name < 0 then Some e.scope
          else None
        in
        is_overloaded
          (Option.bind scope (fun scope ->
               Option.map
                 (fun entry -> entry.Scope.entity)
                 (Scope.find scope name)))
    | Mixfix.Leaf atom -> (
        match atom.form with
        | Parse.Paren inner ->
            overloaded ~bare ~synonym (Operators.tree_of e ctx inner)
        | Parse.Ident ->
            let entity = operand_entity atom in
            (bare && is_overloaded entity)
            || overloaded_field entity
            || (synonym && overloaded_synonym entity)
        | _ -> false)
  in
  let has_lambda argument =
    match argument.Operators.arg_tree with
    | Mixfix.Leaf atom -> written_function atom || clause_lambda atom
    | _ -> false
  in
  let has_clauses = function
    | { Operators.arg_tree = Mixfix.Leaf atom; Operators.arg_checker = None; _ }
      ->
        clause_lambda atom
    | _ -> false
  in
  let function_result =
    match expected with
    | Core.VPi ({ Core.visibility = Core.Explicit; _ }, _, _) -> true
    | _ -> false
  in
  (* A shared datatype head pins the carrier without predicting the codomain. *)
  let constrain_function_domain result =
    match (result, expected) with
    | Core.VPi (given, input, _), Core.VPi (wanted, expected_input, _)
      when given.Core.visibility = Core.Explicit
           && wanted.Core.visibility = Core.Explicit
           && given.irrelevant = wanted.irrelevant -> (
        match (Core.force e.core input, Core.force e.core expected_input) with
        | ( (Core.VDef (id, _) as input),
            (Core.VDef (expected_id, _) as expected_input) )
          when id = expected_id && Session.datatype_of e id <> None ->
            Session.unify e ctx token input expected_input
        | _ -> ())
    | _ -> ()
  in
  let rec returns_type level type_ =
    match Core.force e.core type_ with
    | Core.VPi (_, _, closure) ->
        returns_type (level + 1)
          (Core.instantiate e.core closure (Core.VRigid (level, [])))
    | Core.VSort _ -> true
    | _ -> false
  in
  (* A record can witness a path between maps. If the first field
     proves pointwise agreement, checking it first can identify the
     maps from just one observation. Let the path fix both endpoints. *)
  let rec path_witness (atom : Parse.expr) =
    match atom.form with
    | Parse.Paren inner ->
        Core.tick e.core;
        path_witness inner
    | Parse.Record_expr
        (( _,
           {
             form =
               Parse.Lambda
                 ( [ { visibility = Explicit; type_ = None; pattern = None; _ } ],
                   _ );
             _;
           } )
        :: _) ->
        Options.cubical e.options <> `None
        && Option.is_some (Session.path_type e expected)
    | _ -> false
  in
  (* In [pack _ _ f (λ p → h p)] the target record can determine
     both carriers. A pointwise relation on the second carrier may
     hide a further implicit binder after [p]. *)
  (* A record literal can itself contain the function. Its arguments
     are only visible once the target fixes the record parameters. *)
  let record_law (atom : Parse.expr) =
    (match atom.form with
    | Parse.Record_expr _ -> true
    | _ -> written_function atom)
    &&
    match Core.force e.core expected with
    | Core.VDef (data, _) -> (
        match Session.datatype_of e data with
        | Some { Core.record = true; defined = true; _ } -> true
        | _ -> false)
    | _ -> false
  in
  (* In [combine _ ... (pass λ { ... })], the result can fix the
     missing map before the clauses apply it to a constructor. Scan
     once after a leading explicit hole. *)
  let map_before_proof =
    match arguments with
    | {
        Operators.arg_tree = Mixfix.Leaf { form = Parse.Underscore; _ };
        Operators.arg_visibility = Core.Explicit;
        Operators.arg_checker = None;
        _;
      }
      :: rest ->
        let rec last = function
          | [] -> false
          | [ argument ] ->
              argument.Operators.arg_checker = None
              && (clausal_operand argument.arg_tree
                 || argument.arg_visibility = Core.Explicit
                    &&
                    match argument.arg_tree with
                    | Mixfix.Leaf atom -> path_witness atom || record_law atom
                    | _ -> false)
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
  let index_before_family (argument : Operators.argument)
      (closure : Core.closure) =
    match argument.Operators.arg_tree with
    | Mixfix.Leaf { form = Parse.Underscore; _ }
      when function_result && Options.cubical e.options <> `None -> (
        match closure.Core.body with
        | Core.Pi ({ Core.visibility = Core.Implicit; _ }, Core.Pi _, _)
        | Core.Pi
            ( { Core.visibility = Core.Explicit; _ },
              _,
              Core.Pi ({ Core.visibility = Core.Implicit; _ }, Core.Pi _, _) )
          ->
            true
        | _ -> false)
    | _ -> false
  in
  let absurd_later =
    List.exists (function
      | {
          Operators.arg_tree = Mixfix.Leaf atom;
          Operators.arg_checker = None;
          _;
        } ->
          absurd_function atom
      | _ -> false)
  in
  (* In dependent composition, [(x y : A) → B x y] can fix the family
     required by [{x y : A} → B x y → …]. Checking a polymorphic consumer
     first would specialize [B] at its own hidden indices. *)
  let supplies_relation operands producer =
    let rec relation visibility level type_ =
      match Core.observed e.core (Core.force e.core type_) with
      | Core.VPi (binder, _, body)
        when binder.Core.visibility = visibility && level < ctx.level + 2 ->
          relation visibility (level + 1)
            (Core.instantiate e.core body (Core.VRigid (level, [])))
      | Core.VPi (binder, domain, _)
        when visibility = Core.Implicit
             && binder.Core.visibility = Core.Explicit
             && level = ctx.level + 2 ->
          relation Core.Explicit level domain
      | Core.VFlex
          ( id,
            Core.EApp { Core.operand_raw = Core.VRigid (y, []) }
            :: Core.EApp { Core.operand_raw = Core.VRigid (x, []) }
            :: _ )
        when visibility = Core.Explicit
             && level = ctx.level + 2
             && x = ctx.level
             && y = ctx.level + 1 ->
          id
      | _ -> -1
    in
    match operands with
    | Waiting
        ( { Operators.arg_tree = Mixfix.Leaf { form = Parse.Ident; _ }; _ },
          (Core.VPi ({ Core.visibility = Core.Implicit; _ }, _, _) as consumer),
          false,
          false )
      :: _ ->
        let family = relation Core.Implicit ctx.level consumer in
        family >= 0 && relation Core.Explicit ctx.level producer = family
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
              Operators.arg_tree = Mixfix.Leaf { form = Parse.Paren _; _ };
              Operators.arg_checker = None;
              Operators.arg_binders = [];
              _;
            },
            Core.VPi ({ Core.visibility = Core.Implicit; _ }, hidden, _),
            false,
            false )
        :: _,
        Core.VPi ({ Core.visibility = Core.Explicit; _ }, input, _) ) -> (
        match (Core.force e.core hidden, Core.force e.core input) with
        | Core.VFlex (a, _), Core.VFlex (b, _) when a = b ->
            Core.convertible e.core ctx.level hidden input
        | _ -> false)
    | _ -> false
  in
  (* In a congruence the lambda takes an element of the path's
     carrier. A projection of that element can itself be a path.
     Compare at a fresh point without solving the unknown domain. *)
  let supplies_domain domain family =
    match Core.force e.core domain with
    | Core.VPi ({ Core.visibility = Core.Explicit; _ }, input, _) ->
        let point = Core.VRigid (ctx.level + 1, []) in
        Core.convertible e.core (ctx.level + 2) input
          (Core.apply e.core family point)
    | _ -> false
  in
  (* In [cong f (trans p q)] comparing [f x ≡ f y] with the goal
     can fix the endpoints needed inside [p]. Check [f] and continue
     planning through [{x y} → x ≡ y → f x ≡ f y]. *)
  let congruence (closure : Core.closure) rest =
    let equality id = function
      | Core.App (Core.App (Core.Def head, _), _) -> head = id
      | _ -> false
    in
    match (expected, rest, closure.body) with
    | ( Core.VDef (id, _),
        [ { Operators.arg_visibility = Core.Explicit; _ } ],
        Core.Pi
          ( { visibility = Core.Implicit; _ },
            _,
            Core.Pi
              ( { visibility = Core.Implicit; _ },
                _,
                Core.Pi
                  ( { visibility = Core.Explicit; _ },
                    Core.App (Core.App (input, Core.Var 1), Core.Var 0),
                    Core.App
                      ( Core.App (output, Core.App (Core.Var 3, Core.Var 2)),
                        Core.App (Core.Var 3, Core.Var 1) ) ) ) ) ) ->
        equality id input && equality id output
        && Session.builtin e "EQUALITY" = Some id
    | _ -> false
  in
  let rec plan term applied_family defer_functions type_
      (arguments : Operators.argument list) operands =
    match (Core.force e.core type_, arguments) with
    | ( Core.VPi
          ( binder,
            domain,
            ({ Core.body = Core.Pi (next, input, _); _ } as closure) ),
        family :: proof :: rest )
      when Options.cubical e.options <> `None
           && binder.Core.visibility = Core.Explicit
           && next.Core.visibility = Core.Explicit
           && (not
                 (binder.erased || binder.irrelevant || next.erased
                || next.irrelevant))
           && family.Operators.arg_visibility = Core.Explicit
           && proof.Operators.arg_visibility = Core.Explicit
           && family.arg_name = None && proof.arg_name = None
           && has_lambda family && operand proof
           && (not (has_lambda proof))
           && unknown_domain ctx.level domain
           &&
           let path =
             Core.eval e.core
               ({ Core.operand_raw = Core.VRigid (ctx.level, []) }
               :: closure.Core.env)
               input
           in
           match Session.path_type e path with
           | Some (_, line, _, _) ->
               (returns_type ctx.level domain || supplies_domain domain line)
               && not
                    (Core.free_in 0 input
                    && Session.mentions e
                         (Session.bind e ctx "" binder domain)
                         ctx.level path)
           | None -> false ->
        (* In [subst (λ p → ...) q], the path [q] can determine whether
           [p i] is interval application. Its domain is independent of
           the family. Check it first, but apply in source order. *)
        let input =
          Core.eval e.core
            ({ Core.operand_raw = Core.VDef (Core.erased, []) } :: closure.env)
            input
        in
        let path = check e ctx proof input in
        (* Inferring the path through a square can leave equations waiting
           on its faces. Retry them before classifying the motive's binder. *)
        if Core.postponed e.core <> [] && unknown_domain ctx.level domain then
          Metas.finish_declaration ~defer:true e (Core.meta_count e.core);
        let motive = check e ctx family domain in
        let next =
          Core.instantiate e.core closure (Session.eval e ctx motive)
        in
        let result = Session.instantiate_pi e next (Session.eval e ctx path) in
        plan term applied_family defer_functions result rest
          (Ready path :: Ready motive :: operands)
    | Core.VPi (binder, domain, closure), [ argument ]
      when binder.Core.visibility = Core.Explicit
           && (not (binder.irrelevant || binder.erased))
           && argument.Operators.arg_visibility = Core.Explicit
           && argument.arg_name = None && argument.arg_binders = []
           && argument.arg_checker = None
           && operand argument
           && supplies_hidden_input operands domain ->
        check_final term applied_family defer_functions operands argument domain
          closure
    | Core.VPi (binder, domain, closure), argument :: rest
      when binder.Core.visibility = argument.Operators.arg_visibility
           && (match argument.arg_name with
              | None -> true
              | Some name -> String.equal name binder.name)
           && operand argument
           && not (depends binder domain closure) ->
        plan term applied_family defer_functions
          (Core.instantiate e.core closure (Core.VDef (Core.erased, [])))
          rest
          (Waiting (argument, domain, binder.irrelevant, binder.erased)
          :: operands)
    | ( Core.VPi (binder, domain, closure),
        ({
           Operators.arg_visibility = Core.Explicit;
           Operators.arg_name = None;
           Operators.arg_tree =
             ( Mixfix.Leaf { form = Parse.Ident; _ }
             | Mixfix.Apply (Mixfix.Leaf { form = Parse.Ident; _ }, _) ) as tree;
           Operators.arg_binders = [];
           Operators.arg_checker = None;
         } as argument)
        :: [] )
      when binder.Core.visibility = Core.Explicit
           && (not binder.irrelevant)
           && (((not binder.erased) && supplies_relation operands domain)
              ||
              match tree with
              | Mixfix.Leaf { first; last; _ } when first = last ->
                  List.exists
                    (function
                      | Waiting _ as operand -> waits operand | _ -> false)
                    operands
                  && Context.lookup ctx (Session.text e first) >= 0
              | _ -> false) ->
        (* A named producer, including a partial application, can fix the
           relation before a consumer's hidden binders specialize it.
           Only a bare local can supply the unrelated waiting case. *)
        check_final term applied_family defer_functions operands argument domain
          closure
    | Core.VPi (binder, domain, closure), argument :: (_ :: _ as rest)
      when map_before_proof
           && binder.Core.visibility = Core.Explicit
           && (not (binder.erased || binder.irrelevant))
           && argument.Operators.arg_visibility = Core.Explicit
           && argument.arg_name = None
           && argument.arg_checker = None
           && operand argument
           && not (clausal_operand argument.arg_tree) ->
        let argument = check e ctx argument domain in
        let result =
          Core.instantiate e.core closure (Session.eval e ctx argument)
        in
        plan term applied_family defer_functions result rest
          (Ready argument :: operands)
    | ( Core.VPi (binder, domain, closure),
        ({
           Operators.arg_visibility = Core.Explicit;
           Operators.arg_name = None;
           Operators.arg_tree;
           Operators.arg_binders = [];
           Operators.arg_checker = None;
           _;
         } as argument)
        :: rest )
      when binder.Core.visibility = Core.Explicit
           && (not binder.irrelevant)
           && ((returns_clauses arg_tree && unknown_domain ctx.level domain)
              || unknown_result ~through_explicit:false ctx.level domain
              || ((not binder.erased) && congruence closure rest)
              || List.exists has_lambda rest
                 && unknown_result ~through_explicit:true ctx.level domain) ->
        (* In [cong pad p], the result can choose the constructor of
           [pattern pad xs = false ∷ xs]. Keep the written operand in
           this application until then, before synthesizing its lambda. *)
        let synonym =
          match domain with Core.VPi _ -> not binder.erased | _ -> false
        in
        let overloaded = overloaded ~bare:(rest = []) ~synonym arg_tree in
        let kind = operand_kind arg_tree in
        let defer_functions =
          defer_functions
          || (not overloaded)
             && (kind <> `Other
                || List.exists
                     (fun argument ->
                       has_lambda argument
                       || operand_kind argument.Operators.arg_tree <> `Other)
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
          let origin = Operators.tree_token e arg_tree in
          Core.set_origin e.core origin;
          let meta = Core.meta_count e.core in
          let placeholder =
            Session.eval e ctx (Metas.typed_meta e ctx origin domain)
          in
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
        else if (not binder.erased) && congruence closure rest then
          let arg = check e ctx argument domain in
          let result =
            Core.instantiate e.core closure (Session.eval e ctx arg)
          in
          plan term applied_family defer_functions result rest
            (Ready arg :: operands)
        else in_order term operands type_ arguments
    | ( Core.VPi (binder, domain, closure),
        ([] | { Operators.arg_visibility = Core.Explicit; _ } :: _) )
      when binder.Core.visibility = Core.Implicit && binder.irrelevant ->
        Core.set_origin e.core token;
        let evidence =
          Metas.irrelevant_meta e ctx token ~erased:binder.erased domain
        in
        plan term applied_family defer_functions
          (Core.instantiate e.core closure (Session.eval e ctx evidence))
          arguments
          (Ready evidence :: operands)
    | ( Core.VPi (binder, domain, closure),
        ([] | { Operators.arg_visibility = Core.Explicit; _ } :: _) )
      when binder.Core.visibility = Core.Implicit ->
        Core.set_origin e.core token;
        let meta = Metas.omitted_meta e ctx token binder closure domain in
        plan term applied_family defer_functions
          (Core.instantiate e.core closure (Session.eval e ctx meta))
          arguments (Ready meta :: operands)
    | ( Core.VPi (binder, domain, closure),
        ([] | { Operators.arg_visibility = Core.Explicit; _ } :: _) )
      when binder.Core.visibility = Core.Instance
           && binder.irrelevant
           &&
           match arguments with
           | [] -> true
           | argument :: _ -> has_clauses argument || absurd_later arguments ->
        let evidence = Instances.irrelevant_evidence e ctx token in
        plan term applied_family defer_functions
          (Core.instantiate e.core closure
             (Session.eval e ctx (Core.App (Core.Def Core.erased, evidence))))
          arguments
          (Erased_instance (token, binder, domain, evidence) :: operands)
    | ( Core.VPi (binder, domain, closure),
        ({ Operators.arg_visibility = Core.Explicit; _ } as argument) :: rest )
      when binder.Core.visibility = Core.Instance
           && (not binder.irrelevant)
           && (has_clauses argument
              ||
              match rest with
              | [ { Operators.arg_binders = _ :: _; arg_checker = Some _; _ } ]
                ->
                  true
              | _ -> false) ->
        (* Keep planning after instance insertion. The result can determine
           the family of a pattern lambda or the monad of a do continuation
           before checking a use of its bound variable. *)
        let term, next =
          insert_instance e ctx
            (Operators.tree_token e argument.Operators.arg_tree)
            (build term operands) binder domain closure
        in
        plan term applied_family defer_functions next arguments []
    | ((Core.VPi _ | Core.VFlex _) as result), [] ->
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
          ~value:(lazy (Session.eval e ctx term))
          e ctx token result expected;
        term
    | Core.VBlocked (_, _, blocker), []
      when blocker >= 0
           && List.exists (function Waiting _ -> true | _ -> false) operands
           && List.for_all
                (function
                  | Waiting (_, domain, _, _) -> (
                      match Core.force e.core domain with
                      | Core.VBlocked _ | Core.VFlex _ -> false
                      | _ -> true)
                  | Constrained _ -> false
                  | Ready _ | Erased_instance _ -> true)
                operands ->
        (* Agda compares a target early only when it is rigid. A call
           blocked on a metavariable, such as [Sem ?t] in [ev k], can
           unfold to a hidden function type once the operands solve the
           metavariable. Check them first, then insert hidden arguments.
           Agda would postpone an operand whose own type is blocked, such
           as a lambda against [CubeRelConst₀₁ ?n …]. Ag2O keeps comparing
           the result first for those, so that it can fix that type. *)
        in_order term operands type_ []
    | result, [] ->
        Sizes.subtype e ctx token (comparison_family e type_ result) expected;
        build term operands
    | Core.VPi (binder, domain, closure), argument :: (_ :: _ as rest)
      when (function_result || chain)
           && binder.Core.visibility = Core.Explicit
           && argument.Operators.arg_visibility = Core.Explicit
           && Option.is_none argument.arg_name
           && (not binder.irrelevant) && operand argument
           && (returns_type ctx.level domain
              || index_before_family argument closure) ->
        (* A type or family that occurs in the result must be checked first.
           The resulting type can then guide the remaining proofs. *)
        let term = build term operands in
        let argument = check e ctx argument domain in
        let result =
          Core.instantiate e.core closure (Session.eval e ctx argument)
        in
        plan (Core.App (term, argument)) true defer_functions result rest []
    | Core.VPi (binder, domain, closure), argument :: rest
      when binder.Core.visibility = argument.Operators.arg_visibility
           && (match argument.arg_name with
              | None -> true
              | Some name -> String.equal name binder.name)
           && operand argument && absurd_later rest ->
        (* A dependent argument is checked in place, so that a later absurd
           function can still wait for the result. *)
        let argument = check e ctx argument domain in
        let result =
          Core.instantiate e.core closure (Session.eval e ctx argument)
        in
        plan term applied_family defer_functions result rest
          (Ready argument :: operands)
    | ( Core.VPi ({ Core.visibility = Core.Explicit; _ }, _, _),
        ({ Operators.arg_visibility = Core.Explicit; _ } as index)
        :: ({ Operators.arg_visibility = Core.Implicit; _ } as hidden)
        :: (next :: _ as rest) )
      when returns_clauses next.Operators.arg_tree ->
        (* Consume the dependent index and written carrier before the
           result determines the source of the following map. *)
        let term, result =
          apply e ctx token (build term operands) type_ [ index; hidden ]
        in
        plan term applied_family defer_functions result rest []
    | ( Core.VPi ({ Core.visibility = Core.Implicit; _ }, _, _),
        ({ Operators.arg_visibility = Core.Implicit; _ } as argument)
        :: (next :: _ as rest) )
    | ( Core.VPi
          ( { Core.visibility = Core.Explicit; _ },
            _,
            {
              Core.body = Core.Pi ({ Core.visibility = Core.Instance; _ }, _, _);
              _;
            } ),
        ({
           Operators.arg_visibility = Core.Explicit;
           Operators.arg_name = None;
           _;
         } as argument)
        :: (next :: _ as rest) )
      when has_clauses next
           || returns_clauses next.Operators.arg_tree
           ||
           match (argument.Operators.arg_visibility, rest) with
           | ( Core.Implicit,
               [
                 {
                   Operators.arg_visibility = Core.Explicit;
                   Operators.arg_tree = Mixfix.Leaf atom;
                   Operators.arg_checker = None;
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
    let result =
      Core.instantiate e.core closure (Session.eval e ctx argument)
    in
    plan term applied_family defer_functions result []
      (Ready argument :: operands)
  in
  plan term false false type_ arguments []

(* A visible identifier gives a type head without checking its expression.
   Use only rigid datatype heads as evidence against a candidate. In
   particular, a result that depends on a constructor parameter may stay
   unknown until that constructor's term is actually checked. *)
let constructor_from_arguments e ctx ids (arguments : Operators.argument list) =
  let datatype_head = function
    | Core.VDef (id, _) when Session.datatype_of e id <> None -> id
    | _ -> -1
  in
  let rec operand_head level type_ =
    match Core.force e.Session.core type_ with
    | Core.VPi (binder, _, closure) when binder.Core.visibility <> Core.Explicit
      ->
        Core.tick e.core;
        operand_head (level + 1)
          (Core.instantiate e.core closure (Core.VRigid (level, [])))
    | other -> datatype_head other
  in
  let named_head expr =
    let index =
      if expr.Parse.first = expr.last then
        Context.lookup ctx (Session.text e expr.first)
      else -1
    in
    if index >= 0 then operand_head ctx.Context.level (List.nth ctx.types index)
    else
      match Option.map Session.alias_target (Session.find_entity e expr) with
      | Some (Session.Global { id; prefix; _ }) ->
          let _, type_ = global_reference e ctx id prefix in
          operand_head ctx.level type_
      | Some (Session.Generalizable index) when e.generalizing <> None ->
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
         Operators.arg_visibility = Core.Explicit;
         Operators.arg_tree = Mixfix.Leaf atom;
         Operators.arg_binders = [];
         Operators.arg_checker = None;
         _;
        } ->
            Some (atom_head atom)
        | { Operators.arg_visibility = Core.Explicit; _ } -> Some (-1)
        | _ -> None)
      arguments
  in
  let rec matches level heads type_ =
    match heads with
    | [] -> true
    | actual :: rest -> (
        Core.tick e.core;
        match Core.force e.core type_ with
        | Core.VPi (binder, domain, closure) ->
            if binder.Core.visibility <> Core.Explicit then
              matches (level + 1) heads
                (Core.instantiate e.core closure (Core.VRigid (level, [])))
            else
              (actual < 0
              ||
              let expected = operand_head level domain in
              expected < 0 || actual = expected)
              && (rest = []
                 || matches (level + 1) rest
                      (Core.instantiate e.core closure
                         (Core.VRigid (level, []))))
        | target -> (
            (* A path constructor can consume a visible interval after
               its fields. Keep that candidate until the expected
               datatype or another rigid operand selects the owner. *)
            match Session.path_type e target with
            | Some (_, family, _, _) ->
                (actual < 0 || Session.builtin e "INTERVAL" = Some actual)
                && (rest = []
                   || matches (level + 1) rest
                        (Core.apply e.core family (Core.VRigid (level, []))))
            | None -> false))
  in
  let rec choose selected = function
    | [] -> selected
    | id :: rest ->
        Core.tick e.core;
        if matches ctx.level heads (Core.global e.core id).Core.type_value then
          match selected with None -> choose (Some id) rest | Some _ -> None
        else choose selected rest
  in
  if heads = [] then None else choose None ids

(* Overloaded path constructors are owned by the datatype at a fresh
   point of the path family. The resulting head is only a candidate
   filter. The ordinary application check still verifies every endpoint. *)
let rec constructor_result_head e level type_ =
  Core.tick e.Session.core;
  match force_indexed_type e type_ with
  | Core.VPi (_, _, closure) ->
      constructor_result_head e (level + 1)
        (Core.instantiate e.core closure (Core.VRigid (level, [])))
  | Core.VDef (data, _) when Session.datatype_of e data <> None -> Some data
  | Core.VDef _ as target -> (
      match Session.path_type e target with
      | Some (_, family, _, _) ->
          constructor_result_head e (level + 1)
            (Core.apply e.core family (Core.VRigid (level, [])))
      | None -> None)
  | _ -> None

(* Later operands or local uses can determine which datatype this builds.
   The deferred work owns syntax and lexical data only. *)
let postpone_constructor e ctx token ~head ids arguments expected =
  let applied =
    match head with
    | Session.Direct_constructor _ -> arguments <> []
    | Session.Synonym_constructor _ -> true
  in
  let no_instance_arguments id =
    let rec fields parameters type_ =
      Core.tick e.Session.core;
      match type_ with
      | Core.Pi (_, _, rest) when parameters > 0 -> fields (parameters - 1) rest
      | Core.Pi ({ Core.visibility = Core.Instance; _ }, _, _) -> false
      | Core.Pi ({ Core.visibility = Core.Implicit; _ }, _, rest) ->
          fields 0 rest
      | Core.Pi (_, _, rest) when applied -> fields 0 rest
      | _ -> true
    in
    let constructor = Session.constructor_of e id in
    fields constructor.Core.parameters (Core.global e.core id).Core.type_
  in
  if
    not
      (List.for_all
         (fun arg -> Option.is_none arg.Operators.arg_checker)
         arguments)
  then
    Session.fail e token
      "ambiguous constructor: the expected type is not yet known";
  (* A candidate with an instance argument searches the instances of the
     written scope when it is chosen, so keep that scope as for operands. *)
  let searches = not (List.for_all no_instance_arguments ids) in
  let operands =
    match (head, arguments) with
    | Session.Direct_constructor use, [] when not searches ->
        Session.Bare_constructor use
    | _ ->
        Session.Written_constructor
          {
            head;
            operands =
              List.map
                (fun argument ->
                  {
                    Session.constructor_visibility =
                      argument.Operators.arg_visibility;
                    Session.constructor_name = argument.arg_name;
                    Session.constructor_tree = argument.arg_tree;
                    Session.constructor_binders = argument.arg_binders;
                  })
                arguments;
            operand_scope = e.scope;
            operand_fixities = e.fixities;
            operand_notations = e.field_notations;
            operand_erasing = e.erasing;
            operand_compile_time = e.compile_time;
            operand_instances = e.scoped_instances;
          }
  in
  Core.set_origin e.core token;
  let constructor_meta = Core.meta_count e.core in
  let term = Metas.typed_meta e ctx token expected in
  e.constructor_obligations <-
    {
      Session.constructor_ctx = ctx;
      Session.constructor_meta;
      Session.constructor_placeholder = Session.eval e ctx term;
      Session.constructor_type = expected;
      Session.constructor_token = token;
      Session.constructor_candidates = ids;
      Session.constructor_operands = operands;
    }
    :: e.constructor_obligations;
  term

(* A recursive premise such as [D (tail σ)] cannot determine [σ]
   by inverting [tail]. Let the application plan compare [D σ] with
   the goal before checking that premise. The field table is indexed
   from the end of the entire constructor telescope. *)
let recursive_index e data forced body =
  let fields = Array.length forced in
  let rec premise hidden computed = function
    | Core.App (fn, arg) ->
        Core.tick e.Session.core;
        let computed =
          computed
          ||
          match arg with
          | Core.App (_, Core.Var i) when i >= 0 && i < hidden ->
              forced.(fields - hidden + i)
          | _ -> false
        in
        premise hidden computed fn
    | Core.Def id -> computed && id = data
    | _ -> false
  in
  let rec skip hidden = function
    | Core.Pi ({ visibility = Core.Implicit; _ }, _, rest) ->
        Core.tick e.core;
        skip (hidden + 1) rest
    | Core.Pi ({ visibility = Core.Explicit; _ }, input, _) when hidden < fields
      ->
        premise hidden false input
    | _ -> false
  in
  skip 1 body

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
    | { Operators.arg_tree = Mixfix.Leaf atom; Operators.arg_checker = None; _ }
      ->
        needs_result atom
    | _ -> false
  in
  let check_id ?(target_blocked = false) id parameters =
    (match use with
    | Session.Written_use token -> Session.note_global e token id
    | Session.Synonym_use _ -> ());
    Session.warn_constructor_use e use ids id;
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
    let indexed =
      match (type_, arguments, expected) with
      | ( Core.VPi ({ visibility = Core.Implicit; _ }, _, closure),
          { Operators.arg_visibility = Core.Explicit; _ } :: _,
          Core.VDef (data, _) ) -> (
          let info = Session.constructor_of e id in
          match info.index_fields with
          | Some forced when info.datatype = data ->
              recursive_index e data forced closure.body
          | _ -> false)
      | _ -> false
    in
    (* A rigid record result can determine the carrier of a hidden function
       before its field is checked. Otherwise [f] in [(f , q) : Choice ?b]
       can be specialized at one hidden argument while the carrier is open.
       A fully applied unindexed record returns its parameters unchanged. *)
    (if target_blocked && arguments <> [] then
       let info = Session.constructor_of e id in
       match Session.datatype_of e info.Core.datatype with
       | Some { Core.record = true; indices = 0; _ }
         when List.compare_length_with arguments info.fields = 0 ->
           let rec compare level type_ = function
             | [] -> (
                 match Core.force e.core type_ with
                 | Core.VDef (data, _) as result when data = info.datatype ->
                     ignore (Core.try_equate e.core ctx.level result expected)
                 | _ -> ())
             | {
                 Operators.arg_visibility = Core.Explicit;
                 arg_name = None;
                 arg_checker = None;
                 arg_binders = [];
                 _;
               }
               :: rest -> (
                 Core.tick e.core;
                 match Core.force e.core type_ with
                 | Core.VPi ({ visibility = Core.Explicit; _ }, _, next) ->
                     compare (level + 1)
                       (Core.instantiate e.core next (Core.VRigid (level, [])))
                       rest
                 | _ -> ())
             | _ -> ()
           in
           compare ctx.level type_ arguments
       | _ -> ());
    if indexed || List.exists clause_operand arguments then
      check_application ~check ~apply e ctx token (Core.Con id) type_ arguments
        expected
    else
      let term, type_ = apply e ctx token (Core.Con id) type_ arguments in
      check_implicit e ctx token term type_ expected
  in
  let choose message = function
    | [ id ] -> id
    | candidates -> (
        match constructor_from_arguments e ctx candidates arguments with
        | Some id -> id
        | None -> Session.fail e token message)
  in
  let of_datatype data =
    List.filter
      (fun id ->
        Core.tick e.Session.core;
        (Session.constructor_of e id).Core.datatype = data)
      ids
  in
  let known_candidates data =
    match ids with
    | [ _ ] -> ids
    | _ -> (
        match of_datatype data with
        | [] ->
            Session.fail e token
              ("no constructor of this name builds "
              ^ Session.show e ctx expected)
        | candidates -> candidates)
  in
  match Core.force e.core expected with
  | Core.VDef (data, spine) when Session.datatype_of e data <> None ->
      let id = choose "ambiguous constructor" (known_candidates data) in
      let info = Session.constructor_of e id in
      let parameters =
        if info.Core.datatype = data then
          Context.take info.parameters (Session.arguments_of_spine e spine)
        else []
      in
      check_id id parameters
  | type_ -> (
      match ids with
      | [ id ] ->
          let target_blocked =
            match type_ with
            | Core.VBlocked (_, _, blocker) -> blocker >= 0
            | _ -> false
          in
          check_id ~target_blocked id []
      | _ -> (
          match constructor_result_head e ctx.Context.level type_ with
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
                     | Core.VFlex _ | Core.VPi _ -> true
                     | Core.VBlocked (_, _, blocker) -> blocker >= 0
                     | _ -> Option.is_some (Session.path_type e type_) ->
                  postpone_constructor e ctx token
                    ~head:(Session.Direct_constructor use) ids arguments
                    expected
              | None ->
                  Session.fail e token
                    "ambiguous constructor: the expected type is not yet known")
          ))

type record_value =
  | Written_field of Parse.expr
  | Module_field of int * Session.entity

(* A record can be selected by its written field names when its type is
   missing. Search the current lexical scope, including qualified names.
   The same binding can be reached by several paths. Each candidate is a
   record type and the number of arguments it takes from the context. *)
let records_with_fields e fields =
  let matches projections =
    let rec find token index =
      index < Array.length projections
      &&
      (Core.tick e.Session.core;
       let projection = Core.global e.core projections.(index) in
       Lex.matches e.tokens token (Core.short_name projection.Core.name)
       || find token (index + 1))
    in
    List.for_all (fun (field, _) -> find field 0) fields
  in
  let matching id =
    match Session.record_origin e id with
    | None -> false
    | Some record -> (
        match Session.datatype_of e record with
        | Some info -> matches info.Core.projections
        | None -> raise (Core.Internal "record origin"))
  in
  let candidates = ref [] in
  let rec consider = function
    | Session.Global { id; prefix; _ } -> (
        let same (other, _) = Int.equal other id in
        match List.find_opt same !candidates with
        | Some (_, captured) ->
            if prefix > captured then
              candidates :=
                (id, prefix)
                :: List.filter (fun entry -> not (same entry)) !candidates
        | None -> if matching id then candidates := (id, prefix) :: !candidates)
    | Session.Ambiguous entities ->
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
    match Core.force e.Session.core type_ with
    | Core.VPi (binder, domain, closure)
      when (not binder.Core.irrelevant) && binder.visibility <> Core.Instance ->
        let argument =
          Session.eval e ctx (Metas.typed_meta e ctx token domain)
        in
        parameters
          (Core.apply e.core value argument)
          (Core.instantiate e.core closure argument)
    | Core.VPi _ ->
        Session.unsupported e token
          "inferring an instance or irrelevant record parameter"
    | Core.VSort _ -> value
    | _ -> raise (Core.Internal "record type parameter telescope")
  in
  parameters (Session.eval e ctx head) type_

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
    | Some { entity = Session.Ambiguous _; _ } -> false
    | Some _ -> true
    | None -> (
        match Session.suffixed_sort scope spelling with
        | Some (Session.Suffixed_sort _) -> true
        | Some Session.Ambiguous_sort -> false
        | None -> Session.fail e token ("not in scope: " ^ spelling))
  in
  let rec expression bound (expr : Parse.expr) =
    Core.tick e.Session.core;
    match expr.form with
    | Parse.Ident when expr.first = expr.last ->
        let spelling = Session.text e expr.first in
        Context.lookup ctx spelling >= 0
        || List.mem spelling bound
        || scoped e.scope expr.first spelling
    | Parse.Ident -> (
        match Session.qualifier e expr with
        | Some scope -> scoped scope expr.first (Session.text e expr.last)
        | None ->
            Session.fail e expr.first
              ("not in scope: " ^ Parse.name_text e.tokens expr))
    | Parse.Literal | Parse.Float | Parse.Question | Parse.Underscore
    | Parse.Absurd_lambda _ ->
        true
    | Parse.Paren inner
    | Parse.Braces inner
    | Parse.Double_braces inner
    | Parse.Named (_, inner) ->
        expression bound inner
    | Parse.Raw_app _ -> tree bound (Operators.tree_of e ctx expr)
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
    | Parse.Generated _ | Parse.Html _ ->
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
        && binders (List.map (Session.text e) binding.names @ bound) rest body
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
        Core.tick e.Session.core;
        let spelling = Session.text e name_token in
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
          (fun (token, _) -> Lex.matches e.Session.tokens token spelling)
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
          Core.tick e.Session.core;
          if field.used then unknown
          else ((field.name_token, field.value) :: field.later) @ unknown)
        index []
      |> List.sort (fun (left, _) (right, _) -> Int.compare left right)

let field_list e tokens =
  let names =
    List.fold_left
      (fun names token ->
        let name = Session.text e token in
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
        Session.unsupported e token "an ignored record field value of this form")
    (repeated @ unknown);
  if repeated <> [] then
    Session.warn e expr.first DuplicateFields
      ("Duplicate " ^ field_list e (List.map fst repeated) ^ " in record");
  if unknown <> [] then
    Session.warn e expr.first TooManyFields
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
          Core.tick e.Session.core;
          match Scope.find scope name with
          | None
          | Some
              {
                entity = Session.Ambiguous _ | Session.Constructors (_ :: _ :: _);
                _;
              } ->
              find found rest
          | Some { entity; _ } -> (
              match found with
              | None -> find (Some (Module_field (token, entity))) rest
              | Some _ ->
                  Session.fail e token
                    ("ambiguous record field from modules: " ^ name)))
    in
    find None modules
  in
  let check_field domain = function
    | Written_field value -> check e ctx value domain
    | Module_field (token, member) -> check_member e ctx token member domain
  in
  let missing_field (binder : Core.binder) closure projection domain =
    match (inherit_field, binder.Core.visibility) with
    | Some inherited, Core.Explicit -> inherited projection domain
    | _, Core.Instance ->
        Instances.resolve_binder e ctx expr.first binder domain
    | _ ->
        (* A field's tactic solves it, as for an omitted argument. *)
        Core.set_origin e.core expr.first;
        Metas.omitted_meta e ctx expr.first binder closure domain
  in
  match Core.force e.core expected with
  | Core.VDef (data, spine) -> (
      match Session.datatype_of e data with
      | Some { Core.record = true; _ }
        when (Core.global e.core data).Core.sealed ->
          Session.fail e expr.first
            (Printf.sprintf
               "Constructor of %s is abstract, thus, not in scope here"
               (Core.short_name (Core.global e.core data).Core.name))
      | Some ({ Core.record = true; _ } as info) ->
          let constructor = info.Core.constructors.(0) in
          if e.compile_time = 0 && Session.Ids.mem e.session.erased constructor
          then
            Session.fail e expr.first
              "[RecordIsErased] A record expression corresponding to an erased \
               record constructor must only be used in erased settings";
          let parameters =
            Context.take info.parameters (Session.arguments_of_spine e spine)
          in
          let type_ =
            ref
              (List.fold_left (Session.instantiate_pi e)
                 (Core.global e.core constructor).Core.type_value parameters)
          in
          let term = ref (Core.Con constructor) in
          (* The written field names stand for the record's projections. *)
          if Session.navigating e then
            Array.iter
              (fun projection ->
                let name =
                  Core.short_name (Core.global e.core projection).Core.name
                in
                List.iter
                  (fun (token, _) ->
                    if Lex.matches e.Session.tokens token name then
                      Session.note_global e token projection)
                  fields)
              info.projections;
          let fields = index_record_fields e fields in
          let missing = ref [] in
          Array.iter
            (fun projection ->
              let name =
                Core.short_name (Core.global e.core projection).Core.name
              in
              let value =
                match consume_record_field e fields name with
                | Some _ as written -> written
                | None -> module_field name
              in
              if Option.is_none value then missing := name :: !missing;
              match (Core.force e.core !type_, value) with
              | Core.VPi (binder, domain, closure), value
                when binder.Core.irrelevant ->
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
                        (Metas.irrelevant_meta e ctx expr.first
                           ~erased:binder.erased domain));
                  term := Core.App (!term, Core.Def Core.erased);
                  type_ :=
                    Core.instantiate e.core closure
                      (Core.VDef (Core.erased, []))
              | Core.VPi (binder, domain, closure), value ->
                  let checked =
                    match value with
                    | Some value -> check_field domain value
                    | None -> missing_field binder closure projection domain
                  in
                  term := Core.App (!term, checked);
                  type_ :=
                    Core.instantiate e.core closure (Session.eval e ctx checked)
              | _ -> raise (Core.Internal "record constructor arity"))
            info.projections;
          check_unused_record_fields e ctx expr fields
            ~record:(Core.short_name (Core.global e.core data).Core.name)
            ~missing:(List.rev !missing);
          !term
      | _ ->
          Session.fail e expr.first
            (Session.show e ctx expected ^ " is not a record type"))
  | other ->
      Session.fail e expr.first
        (Session.show e ctx other ^ " is not a record type")

(* A sort name applied to a level. [check] checks the level. *)
let sort_application ~check e ctx token universe arguments =
  match (universe, arguments) with
  | Session.Set_name, [] ->
      ( Core.Sort (Core.Universe (Core.Def Core.level_zero)),
        Core.VSort (Core.VUniverse (Operators.closed_level 1)) )
  | Session.Prop_name, [] ->
      require_prop e token;
      ( Core.Sort (Core.Proposition (Core.Def Core.level_zero)),
        Core.VSort (Core.VUniverse (Operators.closed_level 1)) )
  | Session.Omega_name, [] ->
      (Core.Sort (Core.Omega 0), Core.VSort (Core.VOmega 1))
  | Session.Level_universe_name, [] ->
      ( Core.Sort Core.Level_universe,
        Core.VSort (Core.VUniverse (Operators.closed_level 1)) )
  | Session.Level_universe_name, _ ->
      Session.fail e token "LevelUniv takes no arguments"
  | Session.Interval_universe_name, [] ->
      ( Core.Sort Core.Interval_universe,
        Core.VSort (Core.VStrict (Operators.closed_level 1)) )
  | Session.Strict_name, [] ->
      require_two_level e token;
      ( Core.Sort (Core.Strict (Core.Def Core.level_zero)),
        Core.VSort (Core.VStrict (Operators.closed_level 1)) )
  | Session.Strict_omega_name, [] ->
      require_two_level e token;
      (Core.Sort (Core.Strict_omega 0), Core.VSort (Core.VStrict_omega 1))
  | Session.Prop_omega_name, [] ->
      require_prop e token;
      (Core.Sort (Core.Proposition_omega 0), Core.VSort (Core.VOmega 1))
  | ( (Session.Set_name | Session.Prop_name | Session.Strict_name),
      [
        {
          Operators.arg_visibility = Core.Explicit;
          Operators.arg_tree;
          Operators.arg_checker;
          _;
        };
      ] ) ->
      if universe = Session.Prop_name then require_prop e token;
      if universe = Session.Strict_name then require_two_level e token;
      if not (Options.universe_polymorphism e.Session.options) then
        Session.fail e token
          "Universe polymorphism is disabled (use option \
           --universe-polymorphism to allow level arguments to sorts)";
      let level_type = Core.VDef (Core.level_type, []) in
      let level =
        match arg_checker with
        | Some checker -> checker ctx level_type
        | None -> check e ctx arg_tree level_type
      in
      let successor = Core.level_successor e.core (Session.eval e ctx level) in
      if universe = Session.Strict_name then
        (Core.Sort (Core.Strict level), Core.VSort (Core.VStrict successor))
      else if universe = Session.Set_name then
        (Core.Sort (Core.Universe level), Core.VSort (Core.VUniverse successor))
      else
        ( Core.Sort (Core.Proposition level),
          Core.VSort (Core.VUniverse successor) )
  | _ -> Session.fail e token "a sort takes at most one explicit level argument"
