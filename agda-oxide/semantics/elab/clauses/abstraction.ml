module Telescope = Abstraction_telescope
module Terms = Abstraction_terms

let rewrite_records, equality_type, free_levels =
  Terms.(rewrite_records, equality_type, free_levels)

type equation = Telescope.equation =
  | Plain
  | Bound_equation of int * Term.term
  | Rewrite_equation of Term.term * Term.term * Term.term

type item = Telescope.item = {
  item_binder : Term.binder;
  item_term : Term.term;
  item_value : Term.value;
  item_type : Term.value;
  item_equation : equation;
}

let ill_formed e token reason =
  Session.fail e token
    ("the type of the generated with-function is not well-formed: " ^ reason)

(* Whether the sort of the generated type is known. It can wait for a branch
   to solve an inferred type. *)
let sort_is_known e outer token type_ =
  try Kernel.sort_is_known e outer type_
  with Kernel.Ill_typed reason -> ill_formed e token reason

(* Declare the auxiliary function as a helper of the clause's owner. *)
let declare (e : Session.state) owner outer type_ =
  e.auxiliaries <- e.auxiliaries + 1;
  let name =
    Printf.sprintf "%s-with-%d"
      (Term.short_name (Term.global e.core owner).Term.name)
      e.auxiliaries
  in
  let auxiliary = Session.add_function e outer name type_ in
  Session.Ids.replace e.with_parents auxiliary owner;
  (* Seal before compilation so nested helpers inherit NON_TERMINATING. *)
  (match Session.Ids.find_opt e.session.seals owner with
  | Some ({ Session.owner = Session.Non_terminating; _ } as seal) ->
      Session.withhold e auxiliary seal
  | _ -> ());
  auxiliary

(* The arguments that the clause passes to the auxiliary function. *)
let call_arguments (telescope : Telescope.t) =
  let scope = telescope.draft.scope in
  let pass slot =
    if slot < scope.parent_size then Term.Var (scope.parent_size - 1 - slot)
    else scope.extra.(slot - scope.parent_size)
  in
  let pass_item { item_binder; item_term; item_equation; _ } =
    let value =
      if item_binder.irrelevant then Term.App (Term.Def Term.erased, item_term)
      else item_term
    in
    match item_equation with
    | Plain -> [ value ]
    | Rewrite_equation (proof, _, _) -> [ value; proof ]
    | Bound_equation _ -> (
        match Session.builtin scope.state "REFL" with
        | Some refl -> [ value; Term.Con refl ]
        | None -> raise (Term.Internal "REFL builtin"))
  in
  List.init scope.problem.flexible pass
  @ List.map pass telescope.before
  @ List.concat_map pass_item (Array.to_list scope.items)
  @ List.map pass telescope.after

(* The scope of the auxiliary function's clauses. *)
type body = {
  ctx : Session.ctx;
  target : Term.value;
  (* The values of the clause's slots that are no parameters, newest first. *)
  definitions : Term.term list;
  (* Those whose name no longer has the type that its variable has. *)
  ill_typed : int list;
}

(* Bind the parameters of the auxiliary function. *)
let open_parameters (telescope : Telescope.t) ~transported outer auxiliary =
  let { Telescope.state = e; problem; _ } = telescope.draft.scope in
  let name slot =
    match
      List.find_opt
        (fun (original, _) -> telescope.positions.(original) = slot)
        transported
    with
    | Some (_, name) -> name
    | None -> ""
  in
  let type_ = ref (Term.global e.core auxiliary).Term.type_value in
  for slot = 0 to problem.flexible - 1 do
    type_ :=
      Session.instantiate_pi e !type_ (Context.slot_value e.core outer slot)
  done;
  let ctx = ref outer in
  for slot = problem.flexible to telescope.size - 1 do
    match Eval.force e.core !type_ with
    | Term.VPi (binder, domain, closure) ->
        let variable = Term.VRigid (!ctx.Context.level, []) in
        ctx := Session.bind e !ctx (name slot) binder domain;
        type_ := Eval.instantiate e.core closure variable
    | _ -> raise (Term.Internal "auxiliary telescope")
  done;
  { ctx = !ctx; target = !type_; definitions = []; ill_typed = [] }

(* The values of the clause's slots, over the parameters. *)
let parameter_env (telescope : Telescope.t) =
  let { Telescope.problem; ctx; _ } = telescope.draft.scope in
  List.mapi
    (fun index value ->
      let slot = ctx.level - 1 - index in
      let position = telescope.positions.(slot) in
      if slot < problem.flexible then value
      else if position >= 0 then
        { Term.operand_raw = Term.VRigid (position, []) }
      else { Term.operand_raw = Term.zero_level })
    ctx.env

(* Define the remaining slots of the clause over the parameters. *)
let define_slots (telescope : Telescope.t) body =
  let scope = telescope.draft.scope in
  let { Telescope.state = e; problem = p; ctx; _ } = scope in
  let env = parameter_env telescope in
  let transport value = Eval.eval e.core env (Telescope.quote scope value) in
  let define body slot =
    let original = Context.slot_value e.core ctx slot in
    let value = transport original in
    let position = transport (Context.slot_type ctx slot) in
    let level = body.ctx.Context.level in
    (* A constructor field that is a pattern variable stands for that variable
       at its abstracted type. Any other position keeps the type it has in the
       parent clause, as Agda's with-function patterns do. If the parent named
       it while its variable's abstracted type differs, the name is ill-typed
       after the abstraction. *)
    let type_, is_ill_typed =
      match Eval.force e.core original with
      | Term.VRigid (variable, [])
        when variable >= p.flexible && Telescope.is_bound scope variable ->
          let own = Context.slot_type body.ctx telescope.positions.(variable) in
          if not (Telescope.is_exposed p slot || Telescope.is_exposed p variable)
          then (own, false)
          else (position, not (Unify.convertible e.core level position own))
      | _ -> (position, false)
    in
    let definition = Eval.quote e.core level value in
    telescope.positions.(slot) <- level;
    {
      body with
      ctx =
        Session.define e body.ctx "" (Context.slot_binder ctx slot) type_ value;
      definitions = definition :: body.definitions;
      ill_typed =
        (if is_ill_typed then level :: body.ill_typed else body.ill_typed);
    }
  in
  List.fold_left
    (fun body slot ->
      if Telescope.is_bound scope slot then body else define body slot)
    body
    (Telescope.own_slots scope)

(* The boundaries that the branches must meet. [parameters] is the scope of the
   parameters alone. *)
let abstract_boundaries (telescope : Telescope.t) ~faces ~arguments parameters
    body =
  let { Telescope.state = e; token; ctx; _ } = telescope.draft.scope in
  let actual =
    lazy
      (List.rev_map
         (fun argument -> { Term.operand_raw = Session.eval e ctx argument })
         arguments)
  in
  let endpoint (original, abstracted) =
    let term = Telescope.move telescope telescope.size !abstracted in
    let restored = Eval.eval e.core (Lazy.force actual) term in
    if not (Unify.convertible e.core ctx.level restored original) then
      Session.unsupported e token "a path endpoint changed by with abstraction";
    Session.eval e parameters term
  in
  List.map
    (fun (slot, left, right) ->
      let at_one = endpoint right in
      let at_zero = endpoint left in
      {
        Session.interval_slot = telescope.positions.(slot);
        abstracted_at = Some body.ctx.Context.level;
        at_zero;
        at_one;
      })
    faces

(* The slots that patterns stand for, newest first. Only [with] exposes new
   patterns. A rewrite already supplies [refl]. *)
let exposed_slots (telescope : Telescope.t) =
  let scope = telescope.draft.scope in
  let { Telescope.state = e; problem = p; token; ctx; items; _ } = scope in
  let original =
    List.map
      (Terms.expose e ctx telescope.positions token scope.retains_fields)
      p.exposed
  in
  let expose index { item_binder; item_equation; _ } =
    match item_equation with
    | Rewrite_equation _ -> None
    | (Plain | Bound_equation _) when index < scope.inline_count -> None
    | Plain | Bound_equation _ ->
        Some
          {
            Session.exposed_slot = telescope.value_slots.(index);
            exposed_visibility = item_binder.visibility;
            exposed_name = "w";
            retained_at = None;
          }
  in
  let values =
    List.filter_map Fun.id (List.mapi expose (Array.to_list items))
  in
  List.rev_append values original

(* The names that the clauses inherit. Nested with-clauses also need the
   refined slot of each proof transported by a rewrite, ahead of the original
   enclosing slot. *)
let inherited_names (telescope : Telescope.t) ~transported ~captures =
  let { Telescope.state = e; problem; token; items; _ } =
    telescope.draft.scope
  in
  let item_names index item : Session.binding list =
    match item.item_equation with
    | Plain -> []
    | Bound_equation (binder, _) ->
        let slot = telescope.equation_slots.(index) in
        [ { name = Session.text e binder; slot; token = binder } ]
    | Rewrite_equation _ ->
        List.map
          (fun (slot, name) : Session.binding ->
            { name; slot = telescope.positions.(slot); token })
          transported
  in
  let enclosing (binding : Session.binding) =
    { binding with slot = telescope.positions.(binding.slot) }
  in
  List.concat (List.mapi item_names (Array.to_list items))
  @ List.map enclosing (captures @ problem.inherited)

let refuse_ill_typed e body rows =
  let is_ill_typed slot = List.mem slot body.ill_typed in
  let check_name (binding : Session.binding) =
    if is_ill_typed binding.slot then
      Session.fail e binding.token
        ("ill-typed pattern after with abstraction: " ^ binding.name)
  in
  let check_dot ((expr : Parse.expr), slot) =
    if is_ill_typed slot then
      Session.fail e expr.first "ill-typed dot pattern after with abstraction"
  in
  if body.ill_typed <> [] then
    List.iter
      (fun (row : Session.row) ->
        List.iter check_name row.bindings;
        List.iter check_dot row.dots)
      rows

let compile_clauses (e : Session.state) (problem : Session.problem) ~parameters
    ~definitions =
  let compile () =
    if problem.boundaries <> [] then Clauses.compile e problem
    else
      let tree =
        Definitions.compile_clause_bodies ~parameters ~definitions e problem
      in
      (* Check excluded clauses under their own patterns. *)
      Definitions.check_unreachable_clauses ~postpone:false e problem;
      tree
  in
  e.nesting <- e.nesting + 1;
  let tree = compile () in
  e.nesting <- e.nesting - 1;
  tree

(* As for a dotted definition, allow irrelevant globals in the body without
   permitting fresh irrelevant pattern variables. *)
let in_irrelevant_body (e : Session.state) compile =
  let erasing = e.erasing and irrelevant_body = e.irrelevant_body in
  e.erasing <- 0;
  e.irrelevant_body <- true;
  Fun.protect compile ~finally:(fun () ->
      e.erasing <- erasing;
      e.irrelevant_body <- irrelevant_body)

(* Branch bodies can solve an inferred result type. Validate the resolved
   telescope before publishing the auxiliary function. *)
let resolve_type (e : Session.state) outer token auxiliary type_ =
  Metas.settle e;
  let type_ = Session.quote_type e outer (Session.eval e outer type_) in
  if not (sort_is_known e outer token type_) then
    ill_formed e token "an unsolved metavariable";
  let global = Term.global e.core auxiliary in
  global.Term.type_ <- Context.close outer type_;
  global.type_value <- Eval.eval e.core [] global.type_

(* Abstract the clause's own variables and goal into [aux Δ₁ w… Δ₂].
   [rows] builds clauses from the parent-to-auxiliary slot map. *)
let abstract ?(retain_records = `None) ?(inline_count = 0) ?(captures = [])
    ?capture ?(arguments = []) (e : Session.state) (p : Session.problem) ctx
    token (items : item list) rows =
  let scope =
    Telescope.open_scope ~retain_records ~inline_count e p ctx token items
  in
  let own = Telescope.own_parameters scope in
  let transports = Option.is_some capture || arguments <> [] in
  let draft = Telescope.draft scope ~transports own in
  let transported = Telescope.transported draft ~capture ~arguments in
  let before, after = Telescope.partition draft ~own ~transported in
  let faces = Telescope.faces draft after in
  let telescope =
    Telescope.place draft ~before ~after
      (Telescope.abstract_values draft ~after ~faces)
  in
  let type_ = Telescope.type_ telescope in
  let outer =
    Terms.outer_context e.core scope.ctx p.flexible telescope.positions
  in
  let is_known = sort_is_known e outer token type_ in
  let auxiliary = declare e p.owner outer type_ in
  let call_arguments = call_arguments telescope in
  let parameters = open_parameters telescope ~transported outer auxiliary in
  let body = define_slots telescope parameters in
  let boundaries =
    abstract_boundaries telescope ~faces ~arguments:call_arguments
      parameters.ctx body
  in
  let exposed = exposed_slots telescope in
  let inherited = inherited_names telescope ~transported ~captures in
  let rows =
    rows telescope.positions inherited telescope.equation_slots
      telescope.value_slots (List.rev exposed)
  in
  refuse_ill_typed e body rows;
  let problem =
    {
      Session.ctx = body.ctx;
      flexible = p.flexible;
      target = body.target;
      rows;
      exposed;
      inherited;
      owner = auxiliary;
      owner_token = token;
      boundaries;
    }
  in
  let definitions = body.definitions in
  let compile () =
    compile_clauses e problem ~parameters:telescope.size ~definitions
  in
  let tree =
    if Telescope.is_irrelevant_field e p then in_irrelevant_body e compile
    else compile ()
  in
  if not is_known then resolve_type e outer token auxiliary type_;
  Session.install e auxiliary
    (Definitions.close_clause_tree ~parameters:telescope.size ~definitions tree);
  e.group <- (auxiliary, token) :: e.group;
  Term.Body
    (List.fold_left
       (fun fn argument -> Term.App (fn, argument))
       (Term.Def auxiliary) call_arguments)
