module Endpoints = Abstraction_endpoints
module Terms = Abstraction_terms

type equation =
  | Plain
  | Bound_equation of int * Term.term
  | Rewrite_equation of Term.term * Term.term * Term.term

type item = {
  item_binder : Term.binder;
  item_term : Term.term;
  item_value : Term.value;
  item_type : Term.value;
  item_equation : equation;
}

(* What to abstract, and the scope it is abstracted from. *)
type scope = {
  state : Session.state;
  problem : Session.problem;
  token : int;
  items : item array;
  (* How many of [items] are matched inline and expose no pattern. *)
  inline_count : int;
  (* The size of the clause's own scope. *)
  parent_size : int;
  (* That scope, or one that extends it by the fields [extra] of a pair whose
     carrier is already matched. *)
  ctx : Session.ctx;
  extra : Term.term array;
  (* Whether a record that an anonymous pattern assembled stays an argument,
     and whether the fields under it do. *)
  retains_records : bool;
  retains_fields : bool;
}

(* Whether the owner is an irrelevant field that copatterns define. *)
let is_irrelevant_field (e : Session.state) (p : Session.problem) =
  e.erasing > 0 && e.active_copatterns <> []
  && Session.Ids.mem e.session.irrelevant p.owner

(* Keep inherited evidence, but bind new patterns at their own relevance. *)
let relevant_binders (e : Session.state) (ctx : Session.ctx) =
  Term.charge e.core ctx.level;
  let relevant (binder : Term.binder) =
    if binder.irrelevant then { binder with irrelevant = false } else binder
  in
  { ctx with Context.binders = List.map relevant ctx.binders }

(* The slots that the clause binds itself, after the [flexible] ones that it
   shares with its definition. *)
let own_slots { problem; ctx; _ } =
  List.init (ctx.level - problem.flexible) (fun k -> problem.flexible + k)

let open_scope ~retain_records ~inline_count (e : Session.state)
    (p : Session.problem) (parent : Session.ctx) token items =
  let specializes =
    parent.first_partial < parent.level
    && p.boundaries = [] && inline_count = 0 && retain_records = `None
    && List.for_all (fun item -> item.item_equation = Plain) items
  in
  let ctx, extra =
    if not specializes then (parent, [||])
    else
      Option.value ~default:(parent, [||])
        (Abstraction_pairs.specialized_pair e parent ~flexible:p.flexible)
  in
  let ctx = if is_irrelevant_field e p then relevant_binders e ctx else ctx in
  let scope =
    {
      state = e;
      problem = p;
      token;
      items = Array.of_list items;
      inline_count;
      parent_size = parent.level;
      ctx;
      extra;
      retains_records = false;
      retains_fields = retain_records = `Through;
    }
  in
  let retains_records =
    match retain_records with
    | `None -> false
    | `All | `Through -> true
    | `Nested -> List.exists (Terms.nested_record e ctx) (own_slots scope)
  in
  { scope with retains_records }

let is_exposed (p : Session.problem) slot =
  List.exists
    (fun (exposed : Session.exposed) -> exposed.exposed_slot = slot)
    p.exposed

(* Whether the slot is a parameter of the auxiliary function, not a definition
   over the parameters. *)
let is_bound scope slot =
  let { state = e; problem = p; ctx; _ } = scope in
  Context.slot_bound ctx slot
  || scope.retains_records && slot >= p.flexible
     && Terms.anonymous_constructor
          ~fields:(scope.retains_fields && not (is_exposed p slot))
          e ctx slot

let quote { state = e; ctx; parent_size; _ } value =
  Eval.quote e.core ctx.level
    (if ctx.level = parent_size then value else Session.refresh e ctx value)

(* How to quote the type of a slot. Structural patterns and functions need a
   fully reduced domain. *)
let domain_quotation scope =
  let core = scope.state.core in
  let exposes_fields item =
    match Eval.force core item.item_value with
    | Term.VCon _ | Term.VLam _ -> true
    | _ -> false
  in
  if
    scope.ctx.level <> scope.parent_size
    || core.call_inference <> Term.Unique
    || Array.exists exposes_fields scope.items
  then quote scope
  else Eval.quote_for_split core scope.ctx.level

(* The goal where the owner's point clauses already compute at the endpoints
   of a path between two of its calls. *)
let compute_points { state = e; _ } target =
  match (e.point_split, Term.spine_view [] target) with
  | ( Some { Session.owner_id; data_id; arity; points },
      (Term.Def path, [ level; family; left; right ]) )
    when Session.builtin e "PATHP" = Some path ->
      let endpoint term =
        match Term.spine_view [] term with
        | Term.Def id, arguments
          when id = owner_id && List.length arguments = arity -> (
            match
              Session.point_with e owner_id data_id (Array.get points)
                (List.rev arguments)
            with
            | Some (env, body) -> Quotation.substitute e.core env body
            | None -> term)
        | _ -> term
      in
      List.fold_left
        (fun fn argument -> Term.App (fn, argument))
        (Term.Def path)
        [ level; family; endpoint left; endpoint right ]
  | _ -> target

(* The terms that the equation of an item needs, over the parent scope. *)
type quoted_equation =
  | No_equation
  | Equals of { universe : Term.term }
  (* The proof and its dependencies stay in the parent scope: a reference to
     its name in the body still has its original type. *)
  | Rewrites of { universe : Term.term; right : Term.term; proof : Term.term }

let quote_equation scope item =
  match item.item_equation with
  | Plain -> No_equation
  | Bound_equation (_, universe) -> Equals { universe }
  | Rewrite_equation (proof, universe, right) ->
      let proof = quote scope (Session.eval scope.state scope.ctx proof) in
      Rewrites { universe; right; proof }

let equation_terms = function
  | No_equation -> []
  | Equals { universe } -> [ universe ]
  | Rewrites { universe; right; proof } -> [ universe; right; proof ]

(* The parts of the auxiliary function's type, over the parent scope. The
   negative variable [-1 - k] stands for the value of item [k], and
   [-1 - n - k] for its equation, among [n] items. *)
type draft = {
  scope : scope;
  (* The type of each parameter, by its slot in the parent. *)
  types : Term.term array;
  mutable target : Term.term;
  (* Whether nothing can mention the only value. It then has no needle. *)
  independent : bool;
  (* The abstracted values, to replace where they occur. *)
  needles : Term.term array;
  item_types : Term.term array;
  equations : quoted_equation array;
  equality : int Lazy.t;
}

let is_rewrite scope =
  match scope.items with
  | [| { item_equation = Rewrite_equation _; _ } |] -> true
  | _ -> false

(* The slots that the auxiliary function takes from the clause. *)
let own_parameters scope = List.filter (is_bound scope) (own_slots scope)

(* A lone plain scrutinee can just partition the telescope. *)
let is_independent scope ~transports parameters target =
  let { state = e; problem = p; ctx; items; _ } = scope in
  match items with
  | [| { item_equation = Plain; item_value; _ } |]
    when (not transports) && p.boundaries = [] && scope.inline_count = 0
         && ctx.level = scope.parent_size ->
      Terms.independent_split e.core ctx.level parameters item_value target
  | _ -> false

let draft scope ~transports parameters =
  let { state = e; problem = p; token; ctx; items; _ } = scope in
  let types = Array.make ctx.level (Term.Var 0) in
  let quote_domain = domain_quotation scope in
  List.iter
    (fun slot -> types.(slot) <- quote_domain (Context.slot_type ctx slot))
    parameters;
  let target = compute_points scope (quote scope p.target) in
  let independent = is_independent scope ~transports parameters target in
  let needles =
    if independent then [||]
    else Array.map (fun item -> quote scope item.item_value) items
  in
  (* Later item types must expose occurrences of earlier scrutinees. *)
  let item_types =
    Array.mapi
      (fun index item ->
        (if index = 0 then quote_domain else quote scope) item.item_type)
      items
  in
  let equality = lazy (Terms.equality_type e token) in
  let target =
    if is_rewrite scope then
      Terms.expose_rewrite e ctx.level (Lazy.force equality) needles.(0)
        p.target target
    else target
  in
  let equations = Array.map (quote_equation scope) items in
  {
    scope;
    types;
    target;
    independent;
    needles;
    item_types;
    equations;
    equality;
  }

(* Pass the proof at [slot] through a fresh argument if its type mentions what
   is abstracted. Other arguments keep their original positions and types. *)
let transport draft ((slot, _) as capture) =
  let { state = e; ctx; _ } = draft.scope in
  Term.tick e.core;
  let type_ = quote draft.scope (Context.slot_type ctx slot) in
  let mark term needle = Terms.replace e needle (Term.Var (-1)) 0 term in
  let marked =
    match draft.equations.(0) with
    | Rewrites { proof; _ } -> mark (mark type_ proof) draft.needles.(0)
    | No_equation | Equals _ -> Array.fold_left mark type_ draft.needles
  in
  if Terms.same_shifted e 0 0 type_ marked then None
  else (
    draft.types.(slot) <- type_;
    Some capture)

(* The proofs to transport, with their names: [capture] alone if there is one,
   or else those among the [arguments] of the call. *)
let transported draft ~capture ~arguments =
  let scope = draft.scope in
  let { state = e; problem = p; ctx; _ } = scope in
  (* Later evidence mentions the rigid variable behind a pattern alias.
     Relevel that variable so dependent proofs follow the same rewrite. *)
  let original ((slot, name) as argument) =
    Term.tick e.core;
    if is_bound scope slot then argument
    else
      match Eval.force e.core (Context.slot_value e.core ctx slot) with
      | Term.VRigid (variable, [])
        when variable < p.flexible && is_bound scope variable ->
          (variable, name)
      | _ -> argument
  in
  let arguments =
    match capture with
    | Some proof -> [ proof ]
    | None when is_rewrite scope ->
        List.sort_uniq
          (fun (a, _) (b, _) -> Int.compare a b)
          (List.map original arguments)
    | None -> List.sort_uniq compare arguments
  in
  List.filter_map (transport draft) arguments

(* The parameters that a type mentions. *)
let dependencies draft parameters term =
  List.filter
    (fun slot -> List.mem slot parameters)
    (Terms.free_levels draft.scope.ctx.level term)

(* Order [members] so that each follows those its type mentions. *)
let sort_by_dependency draft parameters members =
  let visited = ref [] and sorted = ref [] in
  let rec visit slot =
    if not (List.mem slot !visited) then (
      visited := slot :: !visited;
      List.iter
        (fun other -> if List.mem other members then visit other)
        (dependencies draft parameters draft.types.(slot));
      sorted := slot :: !sorted)
  in
  List.iter visit members;
  List.rev !sorted

(* The parameters that the abstracted values depend on, which come first, and
   those that follow the values. *)
let partition draft ~own ~transported =
  let parameters = List.rev_append (List.map fst transported) own in
  let needed = ref [] in
  let rec need slot =
    if not (List.mem slot !needed) then (
      needed := slot :: !needed;
      need_term draft.types.(slot))
  and need_term term = List.iter need (dependencies draft parameters term) in
  if draft.independent then List.iter need own
  else
    Array.iteri
      (fun index needle ->
        need_term needle;
        need_term draft.item_types.(index);
        List.iter need_term (equation_terms draft.equations.(index)))
      draft.needles;
  let is_needed slot = List.mem slot !needed in
  let sort = sort_by_dependency draft parameters in
  let before = sort (List.filter is_needed own) in
  let after = List.filter (fun slot -> not (is_needed slot)) parameters in
  (before, sort after)

(* Whether the only item keeps an equation in a clause for a path. *)
let is_path_equation { problem = p; items; _ } =
  p.boundaries <> []
  &&
  match items with
  | [| { item_equation = Bound_equation _; _ } |] -> true
  | _ -> false

(* The endpoints of the clause's path to abstract along with the goal. *)
let faces draft after =
  let scope = draft.scope in
  let { state = e; problem = p; token; ctx; items; _ } = scope in
  let path_equation = is_path_equation scope in
  let is_unsupported { item_binder; item_equation; _ } =
    item_binder.irrelevant || item_binder.erased
    || (item_equation <> Plain && not path_equation)
  in
  if p.boundaries = [] then []
  else (
    if scope.inline_count <> 0 || Array.exists is_unsupported items then
      Endpoints.unsupported e token;
    let needles = if path_equation then [||] else draft.needles in
    Endpoints.faces e p ctx token after needles (quote scope))

let equation_type draft index universe ~left ~right =
  let id = Lazy.force draft.equality in
  let relation =
    if (Term.datatype_info draft.scope.state.core id).parameters = 2 then
      Term.Def id
    else Term.App (Term.Def id, universe)
  in
  Term.App
    (Term.App (Term.App (relation, draft.item_types.(index)), left), right)

(* Replace each value by its placeholder in all that follows it, and answer
   the types of the equations. As in [foldrM piAbstract], the rightmost binder
   already replaces [x] in the goal of [with f x | x], so [f x] no longer
   matches there. *)
let abstract_values draft ~after ~faces =
  let e = draft.scope.state in
  let count = Array.length draft.scope.items in
  let equation_types = Array.make count None in
  for index = Array.length draft.needles - 1 downto 0 do
    let needle = draft.needles.(index) in
    let placeholder = Term.Var (-1 - index) in
    let replace_value = Terms.replace e needle placeholder 0 in
    let substitute =
      match draft.equations.(index) with
      | No_equation -> replace_value
      | Equals { universe } ->
          equation_types.(index) <-
            Some
              (equation_type draft index universe ~left:needle
                 ~right:placeholder);
          replace_value
      | Rewrites { universe; right; proof } ->
          (* The right endpoint keeps its original dependencies. A rewrite by
             [x ≡ f x] matches [w ≡ f x] and transports the goal to [f x]. *)
          equation_types.(index) <-
            Some (equation_type draft index universe ~left:placeholder ~right);
          (* Abstract the proof before its left endpoint, which may itself
             occur inside the proof. *)
          let equation = Term.Var (-1 - count - index) in
          fun term -> replace_value (Terms.replace e proof equation 0 term)
    in
    for later = index + 1 to count - 1 do
      draft.item_types.(later) <- substitute draft.item_types.(later);
      equation_types.(later) <- Option.map substitute equation_types.(later)
    done;
    List.iter
      (fun slot -> draft.types.(slot) <- substitute draft.types.(slot))
      after;
    List.iter
      (fun (_, (_, left), (_, right)) ->
        left := substitute !left;
        right := substitute !right)
      faces;
    draft.target <- substitute draft.target
  done;
  equation_types

(* Where everything stands in the auxiliary function's telescope. *)
type t = {
  draft : draft;
  before : int list;
  after : int list;
  equation_types : Term.term option array;
  (* The position of each slot of the parent, or -1. *)
  positions : int array;
  value_slots : int array;
  (* The position of the equation of each item, or -1. *)
  equation_slots : int array;
  size : int;
}

let place draft ~before ~after equation_types =
  let { problem = p; ctx; items; _ } = draft.scope in
  let positions =
    Array.init ctx.level (fun slot -> if slot < p.flexible then slot else -1)
  in
  let size = ref p.flexible in
  let next () =
    let slot = !size in
    incr size;
    slot
  in
  let place_slot slot = positions.(slot) <- next () in
  let value_slots = Array.make (Array.length items) 0 in
  let equation_slots = Array.make (Array.length items) (-1) in
  List.iter place_slot before;
  Array.iteri
    (fun index type_ ->
      value_slots.(index) <- next ();
      if Option.is_some type_ then equation_slots.(index) <- next ())
    equation_types;
  List.iter place_slot after;
  {
    draft;
    before;
    after;
    equation_types;
    positions;
    value_slots;
    equation_slots;
    size = !size;
  }

(* Move a term of the draft under the first [base] parameters. *)
let move t base term =
  let { state = e; token; ctx; items; _ } = t.draft.scope in
  let count = Array.length items in
  let of_placeholder index =
    (* For [with x in eq] on a path, only the type of [eq] may abstract [x].
       Keep domains, goal and both faces unchanged. *)
    if is_path_equation t.draft.scope && base <> t.equation_slots.(0) then
      Endpoints.unsupported e token;
    if index >= count then t.equation_slots.(index - count)
    else if items.(index).item_binder.irrelevant then
      Session.unsupported e token
        "a type depending on an irrelevant with-expression"
    else t.value_slots.(index)
  in
  try
    Terms.relevel ~size:ctx.level ~base
      ~of_level:(fun slot -> t.positions.(slot))
      ~of_placeholder term
  with Exit ->
    Session.fail e token
      "cannot abstract here: a variable's type depends on the abstracted value \
       in a way that cannot be reordered"

(* The type of the auxiliary function after the shared slots. *)
let type_ t =
  let { ctx; items; _ } = t.draft.scope in
  let parameter slot =
    let binder = Context.slot_binder ctx slot in
    let binder =
      if binder.visibility = Term.Instance then binder
      else { binder with Term.visibility = Term.Explicit }
    in
    (t.positions.(slot), binder, t.draft.types.(slot))
  in
  let value index item =
    let value =
      (t.value_slots.(index), item.item_binder, t.draft.item_types.(index))
    in
    match t.equation_types.(index) with
    | Some type_ ->
        [ value; (t.equation_slots.(index), Term.explicit "eq", type_) ]
    | None -> [ value ]
  in
  let parameters =
    List.map parameter t.before
    @ List.concat (List.mapi value (Array.to_list items))
    @ List.map parameter t.after
  in
  List.fold_right
    (fun (slot, binder, type_) body ->
      Term.Pi (binder, move t slot type_, body))
    parameters
    (move t t.size t.draft.target)
