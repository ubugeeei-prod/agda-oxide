(* Constructor applications: the candidate that the expected type or the
   operands determine, its check, and the wait when neither does yet. *)

let unknown_type e token =
  Session.fail e token
    "ambiguous constructor: the expected type is not yet known"

(* {1 Postponement} *)

(* Whether choosing this candidate searches for an instance argument. *)
let takes_instance e ~applied id =
  let rec fields parameters type_ =
    Term.tick e.Session.core;
    match type_ with
    | Term.Pi (_, _, rest) when parameters > 0 -> fields (parameters - 1) rest
    | Term.Pi ({ Term.visibility = Term.Instance; _ }, _, _) -> true
    | Term.Pi ({ Term.visibility = Term.Implicit; _ }, _, rest) -> fields 0 rest
    | Term.Pi (_, _, rest) when applied -> fields 0 rest
    | _ -> false
  in
  let constructor = Session.constructor_of e id in
  fields constructor.Term.parameters (Term.global e.core id).Term.type_

(* The candidates that an instance trial can choose from. *)
let trial_candidates e ctx ~head ids arguments =
  match head with
  | Session.Direct_constructor _
    when e.Session.core.operand_capture = None
         && not (Eval.rewriting_active e.core) -> (
      match
        Head_candidates.constructor_argument_check ~inspect_constructors:true e
          ctx arguments
      with
      | Some matches -> List.filter matches ids
      | None -> ids)
  | _ -> ids

let written_operand (argument : Operators.argument) =
  {
    Session.constructor_visibility = argument.arg_visibility;
    constructor_name = argument.arg_name;
    constructor_tree = argument.arg_tree;
    constructor_binders = argument.arg_binders;
  }

(* Later operands or local uses can determine which datatype this builds.
   The deferred work owns syntax and lexical data only. *)
let postpone_constructor (e : Session.state) ctx token ~head ids arguments
    expected =
  let written (argument : Operators.argument) =
    Option.is_none argument.arg_checker
  in
  if not (List.for_all written arguments) then unknown_type e token;
  let applied =
    match head with
    | Session.Direct_constructor _ -> arguments <> []
    | Session.Synonym_constructor _ -> true
  in
  (* A candidate with an instance argument searches the instances of the
     written scope when it is chosen, so keep that scope as for operands. *)
  let searches = List.exists (takes_instance e ~applied) ids in
  let operands =
    match (head, arguments) with
    | Session.Direct_constructor use, [] when not searches ->
        Session.Bare_constructor use
    | _ ->
        let trial_candidates = trial_candidates e ctx ~head ids arguments in
        Session.Written_constructor
          {
            head;
            trial_candidates;
            operands = List.map written_operand arguments;
            operands_in = Session.lexical_state e;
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

(* {1 One candidate} *)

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

let has_recursive_index e id type_ (arguments : Operators.argument list)
    expected =
  match (type_, arguments, expected) with
  | ( Term.VPi ({ visibility = Term.Implicit; _ }, _, closure),
      { arg_visibility = Term.Explicit; _ } :: _,
      Term.VDef (data, _) ) -> (
      let info = Session.constructor_of e id in
      match info.Term.index_fields with
      | Some forced when info.datatype = data ->
          recursive_index e data forced closure.body
      | _ -> false)
  | _ -> false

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
            match Head_names.head_of_atom e ctx atom with
            | Some (Head_names.Head_term (term, actual))
              when Unify.convertible e.core ctx.level actual expected ->
                term
            | _ -> ordinary ())
        | _ -> ordinary ()
      in
      [ first; { field with arg_checker = Some check_field } ]
  | _ -> arguments

(* An absurd function or a function given by clauses among the operands
   needs its domain, which the result type may determine:
   [cons (λ ()) none] against [Fresh (x ∷ [])], or
   [(λ { (there ()) }) ∷ …] against [Apart (0 ∷ 1 ∷ [])]. Such an
   application is checked as a function application, which compares the
   result first, as Agda postpones the lambda until its type is known.

   In [inf (proof , λ where ...)], the result fixes the indices
   needed inside the pair. Inspect just the immediate application so
   nested constructors do not rescan every descendant. *)
let needs_result (argument : Operators.argument) =
  let rec atom_needs_result (expr : Parse.expr) =
    match expr.form with
    | Parse.Paren inner -> atom_needs_result inner
    | Parse.Raw_app atoms -> List.exists Head_operands.clause_lambda atoms
    | _ -> Head_operands.clause_lambda expr
  in
  match argument with
  | { arg_tree = Mixfix.Leaf atom; arg_checker = None; _ } ->
      atom_needs_result atom
  | _ -> false

(* In [eq/ _ _ (u , solve R)], the path between the two sides determines the
   relation, and with it the goal that the macro inspects. Split the proof
   from the sides, so the result is compared before the proof is checked. *)
let relation_proof e ctx (arguments : Operators.argument list) expected =
  match List.rev arguments with
  | ({ arg_visibility = Term.Explicit; arg_name = None; _ } as proof)
    :: (_ :: _ as sides)
    when Head_macros.contains_macro e ctx proof
         && Option.is_some (Session.path_type e expected) ->
      Some (List.rev sides, proof)
  | _ -> None

(* A rigid record result can determine the carrier of a hidden function
   before its field is checked. Otherwise [f] in [(f , q) : Choice ?b]
   can be specialized at one hidden argument while the carrier is open.
   A fully applied unindexed record returns its parameters unchanged. *)
let compare_record_result e ctx id type_ arguments expected =
  let core = e.Session.core in
  let info = Session.constructor_of e id in
  let rec compare level type_ (arguments : Operators.argument list) =
    match arguments with
    | [] -> (
        match Eval.force core type_ with
        | Term.VDef (data, _) as result when data = info.Term.datatype ->
            ignore (Unify.try_equate core ctx.Context.level result expected)
        | _ -> ())
    | {
        arg_visibility = Term.Explicit;
        arg_name = None;
        arg_checker = None;
        arg_binders = [];
        _;
      }
      :: rest -> (
        Term.tick core;
        match Eval.force core type_ with
        | Term.VPi ({ visibility = Term.Explicit; _ }, _, next) ->
            compare (level + 1)
              (Eval.instantiate core next (Term.VRigid (level, [])))
              rest
        | _ -> ())
    | _ -> ()
  in
  match Session.datatype_of e info.Term.datatype with
  | Some { Term.record = true; indices = 0; _ }
    when List.compare_length_with arguments info.fields = 0 ->
      compare ctx.Context.level type_ arguments
  | _ -> ()

let blocked_on_meta = function
  | Term.VBlocked (_, _, blocker) -> blocker >= 0
  | _ -> false

(* Check an application of the constructor [id], chosen among [ids].
   [target_blocked] says that the expected type waits for a metavariable. *)
let check_candidate ~apply ~check (e : Session.state) ctx token ~use ids
    arguments ~target_blocked expected id parameters =
  (match use with
  | Session.Written_use token -> Session.note_global e token id
  | Session.Synonym_use _ -> ());
  Session.warn_constructor_use e use ids id;
  let fixed, arguments =
    Head_elimination.written_parameters ~check e ctx token id arguments
  in
  let parameters =
    match fixed with
    | [] -> parameters
    | _ :: _ ->
        Head_elimination.check_fixed_parameters e ctx token fixed parameters;
        fixed @ List.drop (List.length fixed) parameters
  in
  let type_, arguments =
    Head_elimination.constructor_fields ~check ~fixed:(List.length fixed) e ctx
      id parameters arguments
  in
  let arguments = checked_field check e ctx id ids arguments in
  let result_first = has_recursive_index e id type_ arguments expected in
  if target_blocked && arguments <> [] then
    compare_record_result e ctx id type_ arguments expected;
  let head = Term.Con id in
  if result_first || List.exists needs_result arguments then
    Head_application.check_application ~check ~apply e ctx token head type_
      arguments expected
  else
    match relation_proof e ctx arguments expected with
    | Some (sides, proof) ->
        let term, type_ = apply e ctx token head type_ sides in
        Head_application.check_application ~check ~apply e ctx token term type_
          [ proof ] expected
    | None ->
        let term, type_ = apply e ctx token head type_ arguments in
        Head_elimination.check_implicit e ctx token term type_ expected

(* {1 The choice} *)

(* The candidate of a known datatype that the operands agree with. *)
let choose_in_datatype e ctx token ids arguments expected data =
  let builds id =
    Term.tick e.Session.core;
    (Session.constructor_of e id).Term.datatype = data
  in
  let candidates =
    match ids with [ _ ] -> ids | _ -> List.filter builds ids
  in
  match candidates with
  | [] ->
      Session.fail e token
        ("no constructor of this name builds " ^ Session.show e ctx expected)
  | [ id ] -> id
  | _ :: _ :: _ -> (
      match
        Head_candidates.constructor_from_arguments e ctx candidates arguments
      with
      | Some id -> id
      | None -> Session.fail e token "ambiguous constructor")

(* A projected instance can supply the datatype's parameters. Wait
   to specialize a lambda's hidden binders until that instance has
   had the opportunity to reveal the constructor target. *)
let constructor_target (e : Session.state) arguments expected =
  let projection = function Term.EProj _ -> true | _ -> false in
  let written_function (argument : Operators.argument) =
    match argument with
    | { arg_tree = Mixfix.Leaf atom; arg_checker = None; _ } ->
        Head_operands.written_function atom
    | _ -> false
  in
  match Eval.force e.core expected with
  | Term.VFlex (id, spine)
    when e.instance_obligations <> []
         && List.exists projection spine
         && List.exists written_function arguments
         && Instances.resolve_blocker e id ->
      Eval.force e.core expected
  | target -> target

(* Whether later work can still tell which datatype the target is. *)
let can_become_known e = function
  | Term.VFlex _ | Term.VPi _ -> true
  | Term.VBlocked _ as target -> blocked_on_meta target
  | target -> Option.is_some (Session.path_type e target)

(* Check the unique candidate as an ordinary constructor. Only a datatype
   value expected directly in this context supplies its parameters. *)
let check_constructor ~apply ~check e ctx token ~use ids arguments expected =
  let target = constructor_target e arguments expected in
  let check ?(target_blocked = false) id parameters =
    check_candidate ~apply ~check e ctx token ~use ids arguments ~target_blocked
      expected id parameters
  in
  let choose = choose_in_datatype e ctx token ids arguments expected in
  match (target, ids) with
  | Term.VDef (data, spine), _ when Session.datatype_of e data <> None ->
      let id = choose data in
      let info = Session.constructor_of e id in
      check id
        (if info.Term.datatype = data then
           Context.take info.parameters (Session.arguments_of_spine e spine)
         else [])
  | _, [ id ] -> check ~target_blocked:(blocked_on_meta target) id []
  | _ -> (
      match
        Head_candidates.constructor_result_head e ctx.Context.level target
      with
      | Some data -> check (choose data) []
      | None -> (
          match
            Head_candidates.constructor_from_arguments e ctx ids arguments
          with
          | Some id -> check id []
          | None when can_become_known e target ->
              postpone_constructor e ctx token
                ~head:(Session.Direct_constructor use) ids arguments expected
          | None -> unknown_type e token))
