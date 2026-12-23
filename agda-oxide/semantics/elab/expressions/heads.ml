include Head_names
include Head_elimination
include Head_application
include Head_records

let check_operand, macro_head, clause_lambda =
  Head_operands.(check_operand, macro_head, clause_lambda)

(* A later pair can fix [P] in [{y : A} → P y → Q y] before a
   local [map id (λ f → f x)] commits [f] to an explicit input. *)
let waits_for_local_callback (e : Session.state) ctx (expr : Parse.expr)
    expected =
  let ordinary (b : Term.binder) v =
    b.visibility = v && not (b.erased || b.irrelevant)
  in
  match expr.form with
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
        { form = Raw_app [ { form = Ident; first; last }; _ ]; _ } )
    when first = last
         && String.equal (Session.text e name) (Session.text e first)
         && e.core.call_inference = Term.Unique
         && e.core.faces.path < 0
         && e.core.operand_capture = None
         && not (Eval.rewriting_active e.core) -> (
      match Eval.force e.core expected with
      | Term.VPi (b, _, body) when ordinary b Term.Implicit -> (
          let x = Term.VRigid (ctx.Context.level, []) in
          match Eval.force e.core (Eval.instantiate e.core body x) with
          | Term.VPi (b, domain, _) when ordinary b Term.Explicit -> (
              match Eval.force e.core domain with
              | Term.VFlex (_, Term.EApp arg :: _) -> (
                  match Eval.force e.core (Eval.force_operand e.core arg) with
                  | Term.VRigid (slot, []) -> slot = ctx.level
                  | _ -> false)
              | _ -> false)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* The other operands of a substitution can still determine the path
   inspected by an applied proof macro. Keep the application intact, so
   replay quotes the written arguments in their original scope. *)
let pending_macro (e : Session.state) ctx tree expected =
  let open_goal () =
    (* A relation supplied by instance search can reduce to a path while
       both endpoints still depend on the proof itself. Let the ordinary
       operand checker run that macro in its original context. *)
    match expected with
    | Term.VFlex _ -> false
    | _ -> (
        match Eval.force e.core expected with
        | Term.VDef (id, [ Term.EApp y; Term.EApp _; Term.EApp _; Term.EApp _ ])
          when Session.builtin e "PATHP" = Some id -> (
            match Eval.force e.core (Eval.force_operand e.core y) with
            | Term.VFlex _ -> true
            | _ -> false)
        | _ -> false)
  in
  match tree with
  | Mixfix.Apply (Mixfix.Leaf ({ Parse.form = Parse.Ident; _ } as atom), _ :: _)
  | Mixfix.Leaf
      {
        form =
          Parse.Paren
            {
              form =
                Parse.Raw_app (({ form = Parse.Ident; _ } as atom) :: _ :: _);
              _;
            };
        _;
      }
    when Session.Ids.length e.session.macros > 0
         && Options.cubical e.options <> `None
         && e.core.solution_trail = None
         && e.core.operand_capture = None
         && (not (Eval.rewriting_active e.core))
         && macro_head e ctx atom && open_goal () ->
      Some atom
  | _ -> None

(* Postfix selection can also retain a reexport whose enclosing
   record and principal argument are known. *)
let plain_projections ?(postfix = false) (e : Session.state) candidates =
  List.for_all
    (function
      | Session.Global { id; _ } ->
          (Session.Ids.mem e.session.fields id
          || postfix
             && Session.Ids.mem e.session.field_scoped id
             && not (Session.Ids.mem e.session.not_projection_like id))
          && not
               (Session.Ids.mem e.session.irrelevant id
               || Session.Ids.mem e.session.erased id)
      | _ -> false)
    candidates

(* A visible identifier gives a type head without checking its expression.
   Use only rigid datatype heads as evidence against a candidate. In
   particular, a result that depends on a constructor parameter may stay
   unknown until that constructor's term is actually checked. *)
let constructor_argument_check ~inspect_constructors e ctx
    (arguments : Operators.argument list) =
  let datatype_head = function
    | Term.VDef (id, _) when Session.datatype_of e id <> None -> id
    | _ -> -1
  in
  let rec operand_head level type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi (binder, _, closure) when binder.visibility <> Term.Explicit ->
        Term.tick e.core;
        operand_head (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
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
      | Some (Session.Constructors uses) when inspect_constructors -> (
          match Session.constructor_ids uses with
          | [ id ] ->
              operand_head ctx.level (Term.global e.core id).Term.type_value
          | _ -> -1)
      | Some (Session.Generalizable index)
        when (not inspect_constructors) && e.generalizing <> None ->
          let _, type_ = e.hooks.generalize e index in
          operand_head ctx.level type_
      | _ -> -1
  in
  (* A nested constructor such as [succ (succ z)] preserves the known
     datatype of [z] when every visible meaning has type [D → D].
     Keep this evidence local to instance trials. *)
  let preserves_head id =
    Term.tick e.core;
    match (Term.global e.core id).Term.type_ with
    | Term.Pi
        ({ visibility = Term.Explicit; _ }, Term.Def input, Term.Def output) ->
        input = output && (Session.constructor_of e id).Term.datatype = output
    | _ -> false
  in
  let rec atom_head (expr : Parse.expr) =
    match expr.form with
    | Parse.Ident -> named_head expr
    | Parse.Paren inner -> atom_head inner
    | Parse.Raw_app [ ({ form = Parse.Ident; _ } as head); argument ]
      when inspect_constructors -> (
        match Head_operands.operand_entity e ctx head with
        | Some (Session.Constructors (_ :: _ as uses))
          when List.for_all preserves_head (Session.constructor_ids uses) -> (
            match Operators.tree_of e ctx expr with
            | Mixfix.Apply (Mixfix.Leaf fn, [ Mixfix.Leaf arg ])
              when fn == head && arg == argument ->
                atom_head arg
            | _ -> -1)
        | _ -> -1)
    | _ -> -1
  in
  let heads =
    List.filter_map
      (fun argument ->
        Term.tick e.core;
        match argument with
        | {
         Operators.arg_visibility = Term.Explicit;
         arg_tree = Mixfix.Leaf atom;
         arg_binders = [];
         arg_checker = None;
         _;
        } ->
            Some (atom_head atom)
        | {
         Operators.arg_visibility = Term.Explicit;
         arg_tree = Mixfix.Section_operand (_, slot);
         arg_binders = [];
         arg_checker = None;
         _;
        } ->
            Some (operand_head ctx.level (Context.slot_type ctx slot))
        | { Operators.arg_visibility = Term.Explicit; _ } -> Some (-1)
        | _ -> None)
      arguments
  in
  let rec matches level heads type_ =
    match heads with
    | [] -> true
    | actual :: rest -> (
        Term.tick e.core;
        match Eval.force e.core type_ with
        | Term.VPi (binder, domain, closure) ->
            if binder.visibility <> Term.Explicit then
              matches (level + 1) heads
                (Eval.instantiate e.core closure (Term.VRigid (level, [])))
            else
              (actual < 0
              ||
              let expected = operand_head level domain in
              expected < 0 || actual = expected)
              && (rest = []
                 || matches (level + 1) rest
                      (Eval.instantiate e.core closure
                         (Term.VRigid (level, []))))
        | target -> (
            (* A path constructor can consume a visible interval after
               its fields. Keep that candidate until the expected
               datatype or another rigid operand selects the owner. *)
            match Session.path_type e target with
            | Some (_, family, _, _) ->
                (actual < 0 || Session.builtin e "INTERVAL" = Some actual)
                && (rest = []
                   || matches (level + 1) rest
                        (Eval.apply e.core family (Term.VRigid (level, []))))
            | None -> false))
  in
  if
    heads = []
    || (inspect_constructors && List.for_all (fun head -> head < 0) heads)
  then None
  else
    Some
      (fun id ->
        Term.tick e.core;
        matches ctx.level heads (Term.global e.core id).Term.type_value)

let constructor_from_arguments e ctx ids arguments =
  match
    constructor_argument_check ~inspect_constructors:false e ctx arguments
  with
  | None -> None
  | Some matches ->
      let rec choose selected = function
        | [] -> selected
        | id :: rest ->
            if matches id then
              match selected with
              | None -> choose (Some id) rest
              | Some _ -> None
            else choose selected rest
      in
      choose None ids

(* Overloaded path constructors are owned by the datatype at a fresh
   point of the path family. The resulting head is only a candidate
   filter. The ordinary application check still verifies every endpoint. *)
let rec constructor_result_head e level type_ =
  Term.tick e.Session.core;
  match force_indexed_type e type_ with
  | Term.VPi (_, _, closure) ->
      constructor_result_head e (level + 1)
        (Eval.instantiate e.core closure (Term.VRigid (level, [])))
  | Term.VDef (data, _) when Session.datatype_of e data <> None -> Some data
  | Term.VDef _ as target -> (
      match Session.path_type e target with
      | Some (_, family, _, _) ->
          constructor_result_head e (level + 1)
            (Eval.apply e.core family (Term.VRigid (level, [])))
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
      Term.tick e.Session.core;
      match type_ with
      | Term.Pi (_, _, rest) when parameters > 0 -> fields (parameters - 1) rest
      | Term.Pi ({ Term.visibility = Term.Instance; _ }, _, _) -> false
      | Term.Pi ({ Term.visibility = Term.Implicit; _ }, _, rest) ->
          fields 0 rest
      | Term.Pi (_, _, rest) when applied -> fields 0 rest
      | _ -> true
    in
    let constructor = Session.constructor_of e id in
    fields constructor.Term.parameters (Term.global e.core id).Term.type_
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
        let trial_candidates =
          match head with
          | Session.Direct_constructor _
            when e.core.operand_capture = None
                 && not (Eval.rewriting_active e.core) -> (
              match
                constructor_argument_check ~inspect_constructors:true e ctx
                  arguments
              with
              | Some matches -> List.filter matches ids
              | None -> ids)
          | _ -> ids
        in
        Session.Written_constructor
          {
            head;
            trial_candidates;
            operands =
              List.map
                (fun argument ->
                  {
                    Session.constructor_visibility =
                      argument.Operators.arg_visibility;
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
            operand_instances = e.scoped_instances;
          }
  in
  Term.set_origin e.core token;
  let constructor_meta = Term.meta_count e.core in
  let term = Metas.typed_meta e ctx token expected in
  e.constructor_obligations <-
    {
      Session.constructor_ctx = ctx;
      constructor_meta;
      constructor_placeholder = Session.eval e ctx term;
      constructor_type = expected;
      constructor_token = token;
      constructor_candidates = ids;
      constructor_operands = operands;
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
    | Term.App (fn, arg) ->
        Term.tick e.Session.core;
        let computed =
          computed
          ||
          match arg with
          | Term.App (_, Term.Var i) when i >= 0 && i < hidden ->
              forced.(fields - hidden + i)
          | _ -> false
        in
        premise hidden computed fn
    | Term.Def id -> computed && id = data
    | _ -> false
  in
  let rec skip hidden = function
    | Term.Pi ({ visibility = Term.Implicit; _ }, _, rest) ->
        Term.tick e.core;
        skip (hidden + 1) rest
    | Term.Pi ({ visibility = Term.Explicit; _ }, input, _) when hidden < fields
      ->
        premise hidden false input
    | _ -> false
  in
  skip 1 body

(* Pattern binders are local functions whose body projects the
   last bound variable. Recognize the tree without unfolding it. *)
let pattern_field (e : Session.state) (ctx : Context.t) (atom : Parse.expr) =
  let rec projection = function
    | Term.Proj (term, _, _) ->
        Term.tick e.core;
        projection term
    | Term.Var 0 -> true
    | _ -> false
  in
  let rec body count = function
    | Term.Bind tree when count > 0 ->
        Term.tick e.core;
        body (count - 1) tree
    | Term.Body (Term.Proj _ as term) when count = 0 -> projection term
    | _ -> false
  in
  Context.lookup ctx (Session.text e atom.first) < 0
  &&
  match Session.find_entity e atom with
  | Some (Session.Global { id; prefix; _ })
    when prefix > 0 && prefix <= ctx.level -> (
      let def = Term.global e.core id in
      (not def.sealed)
      &&
      match def.definition with
      | Term.Function { tree = Some tree; _ } -> body prefix tree
      | _ -> false)
  | _ -> false

(* A record constructor resolved by its target can have a final
   field with a hidden telescope. Check a local of that exact type
   whole before inserting implicits under a refined pair. *)
let checked_field check (e : Session.state) ctx id ids arguments =
  match (ids, arguments) with
  | ( _ :: _ :: _,
      [
        ({ Operators.arg_visibility = Term.Explicit; arg_name = None; _ } as
         first);
        ({
           Operators.arg_visibility = Term.Explicit;
           arg_name = None;
           arg_tree =
             Mixfix.Leaf ({ form = Parse.Ident; first = token; last } as atom);
           arg_binders = [];
           arg_checker = None;
         } as field);
      ] )
    when token = last
         && Term.eta_record e.core (Session.constructor_of e id).datatype
         && pattern_field e ctx atom ->
      let check_field (ctx : Context.t) expected =
        let ordinary () = check e ctx field expected in
        match Eval.force e.core expected with
        | Term.VPi ({ visibility = Term.Implicit; _ }, _, _) -> (
            match head_of_atom e ctx atom with
            | Some (Head_term (term, actual))
              when Unify.convertible e.core ctx.level actual expected ->
                term
            | _ -> ordinary ())
        | _ -> ordinary ()
      in
      [ first; { field with arg_checker = Some check_field } ]
  | _ -> arguments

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
    | { Operators.arg_tree = Mixfix.Leaf atom; arg_checker = None; _ } ->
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
    let arguments = checked_field check e ctx id ids arguments in
    let indexed =
      match (type_, arguments, expected) with
      | ( Term.VPi ({ visibility = Term.Implicit; _ }, _, closure),
          { Operators.arg_visibility = Term.Explicit; _ } :: _,
          Term.VDef (data, _) ) -> (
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
       match Session.datatype_of e info.Term.datatype with
       | Some { Term.record = true; indices = 0; _ }
         when List.compare_length_with arguments info.fields = 0 ->
           let rec compare level type_ = function
             | [] -> (
                 match Eval.force e.core type_ with
                 | Term.VDef (data, _) as result when data = info.datatype ->
                     ignore (Unify.try_equate e.core ctx.level result expected)
                 | _ -> ())
             | {
                 Operators.arg_visibility = Term.Explicit;
                 arg_name = None;
                 arg_checker = None;
                 arg_binders = [];
                 _;
               }
               :: rest -> (
                 Term.tick e.core;
                 match Eval.force e.core type_ with
                 | Term.VPi ({ visibility = Term.Explicit; _ }, _, next) ->
                     compare (level + 1)
                       (Eval.instantiate e.core next (Term.VRigid (level, [])))
                       rest
                 | _ -> ())
             | _ -> ()
           in
           compare ctx.level type_ arguments
       | _ -> ());
    if indexed || List.exists clause_operand arguments then
      check_application ~check ~apply e ctx token (Term.Con id) type_ arguments
        expected
    else
      let term, type_ = apply e ctx token (Term.Con id) type_ arguments in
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
        Term.tick e.Session.core;
        (Session.constructor_of e id).Term.datatype = data)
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
  (* A projected instance can supply the datatype's parameters. Wait
     to specialize a lambda's hidden binders until that instance has
     had the opportunity to reveal the constructor target. *)
  let target =
    match Eval.force e.core expected with
    | Term.VFlex (id, spine) as target
      when e.instance_obligations <> []
           && List.exists (function Term.EProj _ -> true | _ -> false) spine
           && List.exists
                (function
                  | {
                      Operators.arg_tree = Mixfix.Leaf atom;
                      arg_checker = None;
                      _;
                    } ->
                      Head_operands.written_function atom
                  | _ -> false)
                arguments ->
        if Instances.resolve_blocker e id then Eval.force e.core expected
        else target
    | target -> target
  in
  match target with
  | Term.VDef (data, spine) when Session.datatype_of e data <> None ->
      let id = choose "ambiguous constructor" (known_candidates data) in
      let info = Session.constructor_of e id in
      let parameters =
        if info.Term.datatype = data then
          Context.take info.parameters (Session.arguments_of_spine e spine)
        else []
      in
      check_id id parameters
  | type_ -> (
      match ids with
      | [ id ] ->
          let target_blocked =
            match type_ with
            | Term.VBlocked (_, _, blocker) -> blocker >= 0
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
                     | Term.VFlex _ | Term.VPi _ -> true
                     | Term.VBlocked (_, _, blocker) -> blocker >= 0
                     | _ -> Option.is_some (Session.path_type e type_) ->
                  postpone_constructor e ctx token
                    ~head:(Session.Direct_constructor use) ids arguments
                    expected
              | None ->
                  Session.fail e token
                    "ambiguous constructor: the expected type is not yet known")
          ))
