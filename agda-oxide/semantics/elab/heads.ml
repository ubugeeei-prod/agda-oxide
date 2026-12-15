include Head_names
include Head_elimination
include Head_application
include Head_records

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
