open Core
open Context
open Session

let free_levels size term =
  let found = ref [] in
  iter_free_levels size
    (fun level -> if not (List.mem level !found) then found := level :: !found)
    term;
  !found

(* Remove a range of binders from a term that does not use them. *)
let rec lower count depth = function
  | Var index when index >= depth ->
      if index < depth + count then raise Exit else Var (index - count)
  | ( Var _ | Def _ | Con _ | Meta _ | Lit _
    | Sort
        ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
        | Level_universe | Size_universe ) ) as term ->
      term
  | Lam (binder, body) -> Lam (binder, lower count (depth + 1) body)
  | Pi (binder, domain, body) ->
      Pi
        ( map_binder_terms (lower count depth) binder,
          lower count depth domain,
          lower count (depth + 1) body )
  | App (fn, argument) -> App (lower count depth fn, lower count depth argument)
  | Proj (record, field, projection) ->
      Proj (lower count depth record, field, projection)
  | Sort (Universe level) -> Sort (Universe (lower count depth level))
  | Sort (Proposition level) -> Sort (Proposition (lower count depth level))
  | Sort (Strict level) -> Sort (Strict (lower count depth level))

(* [λ x y → f x y] and [f] can occur in two quotations of the same
   expression. Peel binders and their matching applications in one pass
   before lowering the head. *)
let eta_head term =
  let rec arguments count index term =
    if index = count then lower count 0 term
    else
      match term with
      | App (fn, Var argument) when argument = index ->
          arguments count (index + 1) fn
      | _ -> raise Exit
  in
  let rec binders count = function
    | Lam (binder, body) when not binder.irrelevant -> binders (count + 1) body
    | Lam _ -> raise Exit
    | body -> arguments count 0 body
  in
  binders 0 term

(* Is [term], found under [depth] more binders, the same as [needle]?
   Placeholders are negative indices and are never shifted. *)
let rec same_shifted depth inner term needle =
  match (term, needle) with
  (* Irrelevant arguments agree whatever their evidence, as in conversion. *)
  | (Def left | App (Def left, _)), (Def right | App (Def right, _))
    when left = Core.erased && right = Core.erased ->
      true
  | Var left, Var right ->
      if right < 0 || right < inner then left = right else left = right + depth
  | Def left, Def right | Con left, Con right | Meta left, Meta right ->
      left = right
  | Lit left, Lit right -> equal_literals left right
  | Lam (_, left), Lam (_, right) -> same_shifted depth (inner + 1) left right
  | Lam _, _ -> (
      try same_shifted depth inner (eta_head term) needle with Exit -> false)
  | _, Lam _ -> (
      try same_shifted depth inner term (eta_head needle) with Exit -> false)
  | Pi (left_binder, left_domain, left), Pi (right_binder, right_domain, right)
    ->
      left_binder.visibility = right_binder.visibility
      && same_shifted depth inner left_domain right_domain
      && same_shifted depth (inner + 1) left right
  | App (left_fn, left), App (right_fn, right) ->
      same_shifted depth inner left_fn right_fn
      && same_shifted depth inner left right
  | Proj (left, left_field, _), Proj (right, right_field, _) ->
      left_field = right_field && same_shifted depth inner left right
  | Sort (Universe left), Sort (Universe right)
  | Sort (Proposition left), Sort (Proposition right)
  | Sort (Strict left), Sort (Strict right) ->
      same_shifted depth inner left right
  | Sort (Omega left), Sort (Omega right)
  | Sort (Strict_omega left), Sort (Strict_omega right)
  | Sort (Proposition_omega left), Sort (Proposition_omega right) ->
      left = right
  | Sort Interval_universe, Sort Interval_universe
  | Sort Level_universe, Sort Level_universe ->
      true
  | Sort Size_universe, Sort Size_universe -> true
  | _ -> false

let rec replace needle placeholder depth term =
  if same_shifted depth 0 term needle then placeholder
  else
    match term with
    | Var _ | Def _ | Con _ | Meta _ | Lit _
    | Sort
        ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
        | Level_universe | Size_universe ) ->
        term
    | Lam (binder, body) ->
        Lam (binder, replace needle placeholder (depth + 1) body)
    | Pi (binder, domain, body) ->
        Pi
          ( map_binder_terms (replace needle placeholder depth) binder,
            replace needle placeholder depth domain,
            replace needle placeholder (depth + 1) body )
    | App (fn, argument) ->
        App
          ( replace needle placeholder depth fn,
            replace needle placeholder depth argument )
    | Proj (record, field, projection) ->
        Proj (replace needle placeholder depth record, field, projection)
    | Sort (Universe level) ->
        Sort (Universe (replace needle placeholder depth level))
    | Sort (Proposition level) ->
        Sort (Proposition (replace needle placeholder depth level))
    | Sort (Strict level) ->
        Sort (Strict (replace needle placeholder depth level))

(* Move a term over the parent context (with placeholders) to a position at
   level [base] of the auxiliary telescope. *)
let relevel ~size ~base ~of_level ~of_placeholder term =
  let rec go depth = function
    | Var index ->
        if index < 0 then Var (base + depth - of_placeholder (-1 - index) - 1)
        else if index < depth then Var index
        else
          let target = of_level (size - 1 - (index - depth)) in
          if target < 0 || target >= base then raise Exit;
          Var (base + depth - target - 1)
    | ( Def _ | Con _ | Meta _ | Lit _
      | Sort
          ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
          | Level_universe | Size_universe ) ) as term ->
        term
    | Lam (binder, body) -> Lam (binder, go (depth + 1) body)
    | Pi (binder, domain, body) ->
        Pi
          ( map_binder_terms (go depth) binder,
            go depth domain,
            go (depth + 1) body )
    | App (fn, argument) -> App (go depth fn, go depth argument)
    | Proj (record, field, projection) ->
        Proj (go depth record, field, projection)
    | Sort (Universe level) -> Sort (Universe (go depth level))
    | Sort (Proposition level) -> Sort (Proposition (go depth level))
    | Sort (Strict level) -> Sort (Strict (go depth level))
  in
  go 0 term

type equation =
  | Plain
  | Bound_equation of int * term
  | Rewrite_equation of term * term * term

type item = {
  item_binder : binder;
  item_term : term;
  item_value : value;
  item_type : value;
  item_equation : equation;
}

let equality_type e token =
  match (builtin e "EQUALITY", standard_equality e) with
  | _, Some (equality, _) -> equality
  | Some _, None ->
      unsupported e token
        "an EQUALITY builtin other than _≡_ {a} {A : Set a} (x : A) : A → Set \
         a with refl : x ≡ x"
  | None, None ->
      fail e token
        "this needs the EQUALITY builtin (import Agda.Builtin.Equality)"

(* Abstract the items out of the goal and of the types of the clause's own
   variables, and move the rest of the clause into an auxiliary function
   [aux Δ₁ w… Δ₂]. [rows] builds that function's clauses from the map of
   parent slots to auxiliary slots and the slots of the abstracted values. *)
let abstract ?(inline_count = 0) ?(captures = []) e (p : problem) ctx token
    (items : item list) rows =
  let core = e.core in
  let size = ctx.level in
  let prefix = p.flexible in
  let count = List.length items in
  let items = Array.of_list items in
  let quote_here value = Core.quote core size value in
  let own = List.init (size - prefix) (fun offset -> prefix + offset) in
  let is_bound level = List.nth ctx.bound (size - 1 - level) in
  let bound = List.filter is_bound own in
  let types = Array.make size (Var 0) in
  List.iter
    (fun level -> types.(level) <- quote_here (slot_type ctx level))
    bound;
  let target = quote_here p.target in
  let target =
    match (e.point_split, Core.spine_view [] target) with
    | ( Some { owner_id = owner; data_id = data; arity = count; points },
        (Def path, [ level; family; x; y ]) )
      when builtin e "PATHP" = Some path ->
        let endpoint term =
          match Core.spine_view [] term with
          | Def id, args when id = owner && List.length args = count -> (
              match
                point_with e owner data (Array.get points) (List.rev args)
              with
              | Some (env, body) -> Quotation.substitute core env body
              | None -> term)
          | _ -> term
        in
        List.fold_left
          (fun f arg -> App (f, arg))
          (Def path)
          [ level; family; endpoint x; endpoint y ]
    | _ -> target
  in
  let target = ref target in
  let needles = Array.map (fun item -> quote_here item.item_value) items in
  let item_types = Array.map (fun item -> quote_here item.item_type) items in
  let equality = lazy (equality_type e token) in
  let equation_terms =
    Array.map
      (fun item ->
        match item.item_equation with
        | Plain -> [||]
        | Bound_equation (_, level) -> [| level |]
        | Rewrite_equation (proof, level, right) ->
            (* Keep the proof and its dependencies in the parent context.
               A reference to its name in the body still has its original type. *)
            [| level; right; quote_here (eval e ctx proof) |])
      items
  in
  (* The variables the abstracted values depend on come first. *)
  let dependencies level =
    List.filter
      (fun other -> List.mem other bound)
      (free_levels size types.(level))
  in
  let needed = ref [] in
  let rec need level =
    if List.mem level bound && not (List.mem level !needed) then (
      needed := level :: !needed;
      List.iter need (dependencies level))
  in
  Array.iteri
    (fun index _ ->
      List.iter need (free_levels size needles.(index));
      List.iter need (free_levels size item_types.(index));
      Array.iter
        (fun term -> List.iter need (free_levels size term))
        equation_terms.(index))
    items;
  let sort members =
    let visited = ref [] in
    let result = ref [] in
    let rec visit level =
      if not (List.mem level !visited) then (
        visited := level :: !visited;
        List.iter
          (fun other -> if List.mem other members then visit other)
          (dependencies level);
        result := level :: !result)
    in
    List.iter visit members;
    List.rev !result
  in
  let first = sort (List.filter (fun level -> List.mem level !needed) bound) in
  let second =
    sort (List.filter (fun level -> not (List.mem level !needed)) bound)
  in
  (* Apply later arguments before abstraction. In [f i x with P x]
     the endpoint [P] must become [P x] for the split to refine it. *)
  let faces =
    List.map
      (fun boundary ->
        if
          inline_count <> 0
          || (not (List.mem boundary.interval_slot second))
          || Array.exists
               (fun item ->
                 item.item_binder.irrelevant || item.item_binder.erased
                 || item.item_equation <> Plain)
               items
        then
          unsupported e token
            "rewrite or with in a clause that binds an interval variable for a \
             path";
        let prepare endpoint =
          let value = Clauses.apply_endpoint e p ctx boundary endpoint in
          (value, ref (quote_here value))
        in
        ( boundary.interval_slot,
          prepare boundary.at_zero,
          prepare boundary.at_one ))
      p.boundaries
  in
  (* Replace each value by its placeholder in everything bound after it. *)
  let equation_types = Array.make count None in
  let record_equation index ~left ~right =
    let universe = equation_terms.(index).(0) in
    let carrier = item_types.(index) in
    let apply argument function_ = App (function_, argument) in
    let proposition =
      Def (Lazy.force equality)
      |> apply universe |> apply carrier |> apply left |> apply right
    in
    equation_types.(index) <- Some proposition
  in
  for index = 0 to count - 1 do
    let needle = needles.(index) in
    let placeholder = Var (-1 - index) in
    let substitute =
      match items.(index).item_equation with
      | Plain | Bound_equation _ -> replace needle placeholder 0
      | Rewrite_equation _ ->
          (* Abstract the proof before its left endpoint, which may itself
             occur inside the proof. The second block of placeholders names
             the equation slots matched by refl. *)
          let proof = equation_terms.(index).(2) in
          let equation = Var (-1 - count - index) in
          fun term ->
            replace needle placeholder 0 (replace proof equation 0 term)
    in
    (match items.(index).item_equation with
    | Plain -> ()
    | Bound_equation _ -> record_equation index ~left:needle ~right:placeholder
    | Rewrite_equation _ ->
        (* The right endpoint keeps its original dependencies. A rewrite by
           [x ≡ f x] matches [w ≡ f x] and transports the goal to [f x]. *)
        let right = equation_terms.(index).(1) in
        record_equation index ~left:placeholder ~right);
    for later = index + 1 to count - 1 do
      needles.(later) <- substitute needles.(later);
      item_types.(later) <- substitute item_types.(later);
      equation_terms.(later) <- Array.map substitute equation_terms.(later)
    done;
    List.iter (fun level -> types.(level) <- substitute types.(level)) second;
    List.iter
      (fun (_, (_, left), (_, right)) ->
        left := substitute !left;
        right := substitute !right)
      faces;
    target := substitute !target
  done;
  (* Positions in the auxiliary telescope. *)
  let of_parent = Array.make size (-1) in
  for level = 0 to prefix - 1 do
    of_parent.(level) <- level
  done;
  let next = ref prefix in
  let assign level =
    of_parent.(level) <- !next;
    incr next
  in
  List.iter assign first;
  let value_slots = Array.make count 0 in
  let equation_slots = Array.make count (-1) in
  for index = 0 to count - 1 do
    value_slots.(index) <- !next;
    incr next;
    if equation_types.(index) <> None then (
      equation_slots.(index) <- !next;
      incr next)
  done;
  List.iter assign second;
  let total = !next in
  let move base term =
    try
      relevel ~size ~base
        ~of_level:(fun level -> of_parent.(level))
        ~of_placeholder:(fun index ->
          if index < count then (
            if items.(index).item_binder.irrelevant then
              unsupported e token
                "a type depending on an irrelevant with-expression";
            value_slots.(index))
          else equation_slots.(index - count))
        term
    with Exit ->
      fail e token
        "cannot abstract here: a variable's type depends on the abstracted \
         value in a way that cannot be reordered"
  in
  let binder_of level = List.nth ctx.binders (size - 1 - level) in
  let parameter level =
    let binder = binder_of level in
    let binder =
      if binder.visibility = Instance then binder
      else { binder with visibility = Explicit }
    in
    (of_parent.(level), binder, types.(level))
  in
  let entries =
    List.map parameter first
    @ List.concat
        (List.init count (fun index ->
             (value_slots.(index), items.(index).item_binder, item_types.(index))
             ::
             (match equation_types.(index) with
             | Some type_ ->
                 [ (equation_slots.(index), Core.explicit "eq", type_) ]
             | None -> [])))
    @ List.map parameter second
  in
  let auxiliary_type =
    List.fold_right
      (fun (slot, binder, type_) body -> Pi (binder, move slot type_, body))
      entries (move total !target)
  in
  let outer = truncate ctx prefix in
  let ill_formed reason =
    fail e token
      ("the type of the generated with-function is not well-formed: " ^ reason)
  in
  let validate term =
    try Kernel.sort_is_known e outer term
    with Kernel.Ill_typed reason -> ill_formed reason
  in
  let checked = validate auxiliary_type in
  e.auxiliaries <- e.auxiliaries + 1;
  let name =
    Printf.sprintf "%s-with-%d"
      (Core.short_name (Core.global core p.owner).name)
      e.auxiliaries
  in
  let auxiliary = add_function e outer name auxiliary_type in
  Ids.replace e.with_parents auxiliary p.owner;
  (* The clause body: the auxiliary function applied to the abstracted values. *)
  let variable level = Var (size - 1 - level) in
  let call = ref (Def auxiliary) in
  let apply argument = call := App (!call, argument) in
  for level = 0 to prefix - 1 do
    apply (variable level)
  done;
  List.iter (fun level -> apply (variable level)) first;
  Array.iter
    (fun item ->
      apply
        (if item.item_binder.irrelevant then
           App (Def Core.erased, item.item_term)
         else item.item_term);
      match item.item_equation with
      | Plain -> ()
      | Bound_equation _ -> (
          match builtin e "REFL" with
          | Some refl -> apply (Con refl)
          | None -> raise (Internal "REFL builtin"))
      | Rewrite_equation (proof, _, _) -> apply proof)
    items;
  List.iter (fun level -> apply (variable level)) second;
  (* The auxiliary function's own context: its parameters, then one defined
     slot for every parent slot that has a definition. *)
  let inner = ref outer in
  let type_ = ref (Core.global core auxiliary).type_value in
  for slot = 0 to prefix - 1 do
    type_ := instantiate_pi e !type_ (slot_value outer slot)
  done;
  for _ = prefix to total - 1 do
    match Core.force core !type_ with
    | VPi (binder, domain, closure) ->
        let variable = VRigid (!inner.level, []) in
        inner := bind e !inner "" binder domain;
        type_ := Core.instantiate core closure variable
    | _ -> raise (Internal "auxiliary telescope")
  done;
  let telescope = !inner in
  let transport_env =
    List.mapi
      (fun index value ->
        let level = size - 1 - index in
        if level < prefix then value
        else if of_parent.(level) >= 0 then VRigid (of_parent.(level), [])
        else Core.zero_level)
      ctx.env
  in
  let transport value = Core.eval core transport_env (quote_here value) in
  let definitions = ref [] in
  let ill_typed = ref [] in
  let exposed_level level =
    List.exists (fun exposed -> exposed.exposed_slot = level) p.exposed
  in
  List.iter
    (fun level ->
      if not (is_bound level) then (
        let value = transport (slot_value ctx level) in
        let position = transport (slot_type ctx level) in
        (* A constructor field that is a pattern variable stands for that
           variable at its abstracted type. Any other position keeps the
           type it has in the parent clause, as Agda's with-function patterns
           do. If the parent named it while its variable's abstracted type
           differs, the name is ill-typed after the abstraction. *)
        let type_ =
          match Core.force core (slot_value ctx level) with
          | VRigid (variable, []) when variable >= prefix && is_bound variable
            ->
              let own = slot_type !inner of_parent.(variable) in
              if not (exposed_level level || exposed_level variable) then own
              else (
                if not (Core.convertible core !inner.level position own) then
                  ill_typed := !inner.level :: !ill_typed;
                position)
          | _ -> position
        in
        definitions := Core.quote core !inner.level value :: !definitions;
        of_parent.(level) <- !inner.level;
        inner := define e !inner "" (binder_of level) type_ value))
    own;
  let boundaries =
    match faces with
    | [] -> []
    | _ ->
        let _, args = Core.spine_view [] !call in
        let actual = List.rev_map (eval e ctx) args in
        let endpoint (original, abstracted) =
          let term = move total !abstracted in
          if
            not
              (Core.convertible core size (Core.eval core actual term) original)
          then unsupported e token "a path endpoint changed by with abstraction";
          eval e telescope term
        in
        List.map
          (fun (slot, left, right) ->
            {
              interval_slot = of_parent.(slot);
              abstracted_at = Some !inner.level;
              at_zero = endpoint left;
              at_one = endpoint right;
            })
          faces
  in
  (* A value abstracted by [with] takes a pattern in every clause below. One
     abstracted by [rewrite] takes none: the only pattern a rewrite has is
     [refl] for its equation, and that is supplied here, not written. *)
  let original =
    List.map
      (fun exposed ->
        { exposed with exposed_slot = of_parent.(exposed.exposed_slot) })
      p.exposed
  in
  let exposed =
    List.rev
      (List.concat
         (List.mapi
            (fun index slot ->
              match items.(index).item_equation with
              | Rewrite_equation _ -> []
              | (Plain | Bound_equation _) when index < inline_count -> []
              | Plain | Bound_equation _ ->
                  [
                    {
                      exposed_slot = slot;
                      exposed_visibility = items.(index).item_binder.visibility;
                      exposed_name = "w";
                    };
                  ])
            (Array.to_list value_slots)))
    @ original
  in
  (* Names bound by [in] or an inline pattern stay in nested with-clauses. *)
  let inherited =
    List.concat
      (List.mapi
         (fun index item ->
           match item.item_equation with
           | Bound_equation (binder, _) ->
               [
                 {
                   name = text e binder;
                   slot = equation_slots.(index);
                   token = binder;
                 };
               ]
           | Plain | Rewrite_equation _ -> [])
         (Array.to_list items))
    @ List.map
        (fun (binding : binding) ->
          { binding with slot = of_parent.(binding.slot) })
        (captures @ p.inherited)
  in
  let rows =
    rows of_parent inherited equation_slots value_slots (List.rev exposed)
  in
  if !ill_typed <> [] then
    List.iter
      (fun row ->
        List.iter
          (fun (binding : binding) ->
            if List.mem binding.slot !ill_typed then
              fail e binding.token
                ("ill-typed pattern after with abstraction: " ^ binding.name))
          row.bindings;
        List.iter
          (fun ((expr : Parse.expr), slot) ->
            if List.mem slot !ill_typed then
              fail e expr.first "ill-typed dot pattern after with abstraction")
          row.dots)
      rows;
  let problem =
    {
      ctx = !inner;
      flexible = prefix;
      target = !type_;
      rows;
      exposed;
      inherited;
      owner = auxiliary;
      owner_token = token;
      boundaries;
    }
  in
  e.nesting <- e.nesting + 1;
  let tree = Clauses.compile e problem in
  e.nesting <- e.nesting - 1;
  (* Branch bodies can solve an inferred result type. Validate the resolved
     telescope before publishing the auxiliary function. *)
  if not checked then (
    Metas.settle e;
    let type_ = quote e outer (eval e outer auxiliary_type) in
    if not (validate type_) then ill_formed "an unsolved metavariable";
    let global = Core.global core auxiliary in
    global.type_ <- close outer type_;
    global.type_value <- Core.eval core [] global.type_);
  let tree =
    List.fold_left (fun tree term -> Bound (term, tree)) tree !definitions
  in
  let rec wrap count tree =
    if count = 0 then tree else wrap (count - 1) (Bind tree)
  in
  install e auxiliary (wrap total tree);
  e.group <- (auxiliary, token) :: e.group;
  Body !call
