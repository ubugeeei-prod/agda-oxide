let free_levels size term =
  let found = ref [] in
  Context.iter_free_levels size
    (fun level -> if not (List.mem level !found) then found := level :: !found)
    term;
  !found

(* Remove a range of binders from a term that does not use them. *)
let rec lower count depth = function
  | Core.Var index when index >= depth ->
      if index < depth + count then raise Exit else Core.Var (index - count)
  | ( Core.Var _ | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) )
    as term ->
      term
  | Core.Lam (binder, body) -> Core.Lam (binder, lower count (depth + 1) body)
  | Core.Pi (binder, domain, body) ->
      Core.Pi
        ( Core.map_binder_terms (lower count depth) binder,
          lower count depth domain,
          lower count (depth + 1) body )
  | Core.App (fn, argument) ->
      Core.App (lower count depth fn, lower count depth argument)
  | Core.Proj (record, field, projection) ->
      Core.Proj (lower count depth record, field, projection)
  | Core.Sort (Core.Universe level) ->
      Core.Sort (Core.Universe (lower count depth level))
  | Core.Sort (Core.Proposition level) ->
      Core.Sort (Core.Proposition (lower count depth level))
  | Core.Sort (Core.Strict level) ->
      Core.Sort (Core.Strict (lower count depth level))

(* [λ x y → f x y] and [f] can occur in two quotations of the same
   expression. Peel binders and their matching applications in one pass
   before lowering the head. *)
let eta_head term =
  let rec arguments count index term =
    if index = count then lower count 0 term
    else
      match term with
      | Core.App (fn, Core.Var argument) when argument = index ->
          arguments count (index + 1) fn
      | _ -> raise Exit
  in
  let rec binders count = function
    | Core.Lam (binder, body) when not binder.Core.irrelevant ->
        binders (count + 1) body
    | Core.Lam _ -> raise Exit
    | body -> arguments count 0 body
  in
  binders 0 term

(* Is [term], found under [depth] more binders, the same as [needle]?
   Placeholders are negative indices and are never shifted. *)
let rec same_shifted depth inner term needle =
  match (term, needle) with
  (* Irrelevant arguments agree whatever their evidence, as in conversion. *)
  | ( (Core.Def left | Core.App (Core.Def left, _)),
      (Core.Def right | Core.App (Core.Def right, _)) )
    when left = Core.erased && right = Core.erased ->
      true
  | Core.Var left, Core.Var right ->
      if right < 0 || right < inner then left = right else left = right + depth
  | Core.Def left, Core.Def right
  | Core.Con left, Core.Con right
  | Core.Meta left, Core.Meta right ->
      left = right
  | Core.Lit left, Core.Lit right -> Core.equal_literals left right
  | Core.Lam (_, left), Core.Lam (_, right) ->
      same_shifted depth (inner + 1) left right
  | Core.Lam _, _ -> (
      try same_shifted depth inner (eta_head term) needle with Exit -> false)
  | _, Core.Lam _ -> (
      try same_shifted depth inner term (eta_head needle) with Exit -> false)
  | ( Core.Pi (left_binder, left_domain, left),
      Core.Pi (right_binder, right_domain, right) ) ->
      left_binder.Core.visibility = right_binder.Core.visibility
      && same_shifted depth inner left_domain right_domain
      && same_shifted depth (inner + 1) left right
  | Core.App (left_fn, left), Core.App (right_fn, right) ->
      same_shifted depth inner left_fn right_fn
      && same_shifted depth inner left right
  | Core.Proj (left, left_field, _), Core.Proj (right, right_field, _) ->
      left_field = right_field && same_shifted depth inner left right
  | Core.Sort (Core.Universe left), Core.Sort (Core.Universe right)
  | Core.Sort (Core.Proposition left), Core.Sort (Core.Proposition right)
  | Core.Sort (Core.Strict left), Core.Sort (Core.Strict right) ->
      same_shifted depth inner left right
  | Core.Sort (Core.Omega left), Core.Sort (Core.Omega right)
  | Core.Sort (Core.Strict_omega left), Core.Sort (Core.Strict_omega right)
  | ( Core.Sort (Core.Proposition_omega left),
      Core.Sort (Core.Proposition_omega right) ) ->
      left = right
  | Core.Sort Core.Interval_universe, Core.Sort Core.Interval_universe
  | Core.Sort Core.Level_universe, Core.Sort Core.Level_universe ->
      true
  | Core.Sort Core.Size_universe, Core.Sort Core.Size_universe -> true
  | _ -> false

let rec replace needle placeholder depth term =
  if same_shifted depth 0 term needle then placeholder
  else
    match term with
    | Core.Var _ | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        term
    | Core.Lam (binder, body) ->
        Core.Lam (binder, replace needle placeholder (depth + 1) body)
    | Core.Pi (binder, domain, body) ->
        Core.Pi
          ( Core.map_binder_terms (replace needle placeholder depth) binder,
            replace needle placeholder depth domain,
            replace needle placeholder (depth + 1) body )
    | Core.App (fn, argument) ->
        Core.App
          ( replace needle placeholder depth fn,
            replace needle placeholder depth argument )
    | Core.Proj (record, field, projection) ->
        Core.Proj (replace needle placeholder depth record, field, projection)
    | Core.Sort (Core.Universe level) ->
        Core.Sort (Core.Universe (replace needle placeholder depth level))
    | Core.Sort (Core.Proposition level) ->
        Core.Sort (Core.Proposition (replace needle placeholder depth level))
    | Core.Sort (Core.Strict level) ->
        Core.Sort (Core.Strict (replace needle placeholder depth level))

(* Move a term over the parent context (with placeholders) to a position at
   level [base] of the auxiliary telescope. *)
let relevel ~size ~base ~of_level ~of_placeholder term =
  let rec go depth = function
    | Core.Var index ->
        if index < 0 then
          Core.Var (base + depth - of_placeholder (-1 - index) - 1)
        else if index < depth then Core.Var index
        else
          let target = of_level (size - 1 - (index - depth)) in
          if target < 0 || target >= base then raise Exit;
          Core.Var (base + depth - target - 1)
    | ( Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
      | Core.Sort
          ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
          | Core.Interval_universe | Core.Level_universe | Core.Size_universe )
        ) as term ->
        term
    | Core.Lam (binder, body) -> Core.Lam (binder, go (depth + 1) body)
    | Core.Pi (binder, domain, body) ->
        Core.Pi
          ( Core.map_binder_terms (go depth) binder,
            go depth domain,
            go (depth + 1) body )
    | Core.App (fn, argument) -> Core.App (go depth fn, go depth argument)
    | Core.Proj (record, field, projection) ->
        Core.Proj (go depth record, field, projection)
    | Core.Sort (Core.Universe level) ->
        Core.Sort (Core.Universe (go depth level))
    | Core.Sort (Core.Proposition level) ->
        Core.Sort (Core.Proposition (go depth level))
    | Core.Sort (Core.Strict level) -> Core.Sort (Core.Strict (go depth level))
  in
  go 0 term

type equation =
  | Plain
  | Bound_equation of int * Core.term
  | Rewrite_equation of Core.term * Core.term * Core.term

type item = {
  item_binder : Core.binder;
  item_term : Core.term;
  item_value : Core.value;
  item_type : Core.value;
  item_equation : equation;
}

(* PLFA's equality has no level argument. Check both complete types
   before building a three-argument equation. Primitives still require
   the universe-polymorphic shape checked by Session.standard_equality. *)
let small_equality e equality =
  let core = e.Session.core in
  let data = Core.datatype_info core equality in
  match Session.builtin e "REFL" with
  | Some refl
    when (not data.Core.record) && data.parameters = 2 && data.indices = 1
         && data.constructors = [| refl |] ->
      let info = Core.constructor_info core refl in
      let hidden name domain body =
        Core.Pi
          ( { (Core.explicit name) with Core.visibility = Core.Implicit },
            domain,
            body )
      in
      let set = Core.Sort (Core.Universe (Core.Def Core.level_zero)) in
      let relation =
        hidden "A" set
          (Core.Pi
             ( Core.explicit "x",
               Core.Var 0,
               Core.Pi (Core.explicit "y", Core.Var 1, set) ))
      in
      let reflexivity =
        hidden "A" set
          (hidden "x" (Core.Var 0)
             (List.fold_left
                (fun fn arg -> Core.App (fn, arg))
                (Core.Def equality)
                [ Core.Var 1; Core.Var 0; Core.Var 0 ]))
      in
      let has_type id expected =
        Core.convertible core 0 (Core.global core id).Core.type_value
          (Core.eval core [] expected)
      in
      info.Core.datatype = equality
      && info.fields = 0 && has_type equality relation
      && has_type refl reflexivity
  | _ -> false

let equality_type e token =
  match (Session.builtin e "EQUALITY", Session.standard_equality e) with
  | _, Some (equality, _) -> equality
  | Some equality, None when small_equality e equality -> equality
  | Some _, None ->
      Session.unsupported e token
        "an EQUALITY builtin other than _≡_ {a} {A : Set a} (x : A) : A → Set \
         a or _≡_ {A : Set} (x : A) : A → Set with refl : x ≡ x"
  | None, None ->
      Session.fail e token
        "this needs the EQUALITY builtin (import Agda.Builtin.Equality)"

(* Abstract the items out of the goal and of the types of the clause's own
   variables, and move the rest of the clause into an auxiliary function
   [aux Δ₁ w… Δ₂]. [rows] builds that function's clauses from the map of
   parent slots to auxiliary slots and the slots of the abstracted values. *)
let abstract ?(inline_count = 0) ?(captures = []) ?capture e
    (p : Session.problem) ctx token (items : item list) rows =
  let core = e.Session.core in
  let size = ctx.Context.level in
  (* An irrelevant projection makes the parent's variables available
     here. The generated with-function can use that evidence, but its
     patterns must introduce new variables at their own relevance. *)
  let under_field =
    e.erasing > 0 && e.active_copatterns <> []
    && Session.Ids.mem e.session.irrelevant p.owner
  in
  let ctx =
    if under_field then (
      Core.charge core size;
      let inherit_binder (binder : Core.binder) =
        if binder.irrelevant then { binder with Core.irrelevant = false }
        else binder
      in
      { ctx with Context.binders = List.map inherit_binder ctx.binders })
    else ctx
  in
  let prefix = p.Session.flexible in
  let count = List.length items in
  let items = Array.of_list items in
  let quote_here value = Core.quote core size value in
  let own = List.init (size - prefix) (fun offset -> prefix + offset) in
  let is_bound level = List.nth ctx.bound (size - 1 - level) in
  let own_bound = List.filter is_bound own in
  let types = Array.make size (Core.Var 0) in
  List.iter
    (fun level -> types.(level) <- quote_here (Context.slot_type ctx level))
    own_bound;
  let target = quote_here p.target in
  let target =
    match (e.point_split, Core.spine_view [] target) with
    | ( Some
          {
            Session.owner_id = owner;
            Session.data_id = data;
            Session.arity = count;
            Session.points;
          },
        (Core.Def path, [ level; family; x; y ]) )
      when Session.builtin e "PATHP" = Some path ->
        let endpoint term =
          match Core.spine_view [] term with
          | Core.Def id, args when id = owner && List.length args = count -> (
              match
                Session.point_with e owner data (Array.get points)
                  (List.rev args)
              with
              | Some (env, body) -> Quotation.substitute core env body
              | None -> term)
          | _ -> term
        in
        List.fold_left
          (fun f arg -> Core.App (f, arg))
          (Core.Def path)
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
            [| level; right; quote_here (Session.eval e ctx proof) |])
      items
  in
  (* A returned proof from an enclosing clause can be passed to the helper
     at its rewritten type. Keep the enclosing context itself at its
     original positions and types. *)
  let capture =
    match (capture, items) with
    | Some (level, _), [| { item_equation = Rewrite_equation _; _ } |] ->
        let type_ = quote_here (Context.slot_type ctx level) in
        let marker = Core.Var (-1) in
        let replaced =
          replace needles.(0) marker 0
            (replace equation_terms.(0).(2) marker 0 type_)
        in
        if same_shifted 0 0 type_ replaced then None
        else (
          types.(level) <- type_;
          capture)
    | _ -> None
  in
  let bound =
    match capture with
    | Some (level, _) -> level :: own_bound
    | None -> own_bound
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
  let first =
    sort (List.filter (fun level -> List.mem level !needed) own_bound)
  in
  let capture =
    match capture with
    | Some (level, _) when List.mem level !needed -> None
    | _ -> capture
  in
  let later =
    List.filter (fun level -> not (List.mem level !needed)) own_bound
  in
  let second =
    sort
      (match capture with Some (level, _) -> level :: later | None -> later)
  in
  (* Apply later arguments before abstraction. In [f i x with P x]
     the endpoint [P] must become [P x] for the split to refine it. *)
  let faces =
    List.map
      (fun boundary ->
        if
          inline_count <> 0
          || (not (List.mem boundary.Session.interval_slot second))
          || Array.exists
               (fun item ->
                 item.item_binder.irrelevant || item.item_binder.erased
                 || item.item_equation <> Plain)
               items
        then
          Session.unsupported e token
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
  (* Build the telescope from the result out, as in Agda's
     [foldrM piAbstract]. In [with f x | x], the rightmost binder has
     already replaced [x] in the goal, so [f x] no longer matches there.
     Earlier binders also abstract the types of later equation proofs. *)
  let equation_types = Array.make count None in
  let record_equation index ~left ~right =
    let universe = equation_terms.(index).(0) in
    let carrier = item_types.(index) in
    let apply argument function_ = Core.App (function_, argument) in
    let proposition =
      let id = Lazy.force equality in
      let relation =
        if (Core.datatype_info core id).parameters = 2 then Core.Def id
        else apply universe (Core.Def id)
      in
      relation |> apply carrier |> apply left |> apply right
    in
    equation_types.(index) <- Some proposition
  in
  for index = count - 1 downto 0 do
    let needle = needles.(index) in
    let placeholder = Core.Var (-1 - index) in
    let substitute =
      match items.(index).item_equation with
      | Plain | Bound_equation _ -> replace needle placeholder 0
      | Rewrite_equation _ ->
          (* Abstract the proof before its left endpoint, which may itself
             occur inside the proof. The second block of placeholders names
             the equation slots matched by refl. *)
          let proof = equation_terms.(index).(2) in
          let equation = Core.Var (-1 - count - index) in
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
      item_types.(later) <- substitute item_types.(later);
      equation_types.(later) <- Option.map substitute equation_types.(later)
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
              Session.unsupported e token
                "a type depending on an irrelevant with-expression";
            value_slots.(index))
          else equation_slots.(index - count))
        term
    with Exit ->
      Session.fail e token
        "cannot abstract here: a variable's type depends on the abstracted \
         value in a way that cannot be reordered"
  in
  let binder_of level = List.nth ctx.binders (size - 1 - level) in
  let parameter level =
    let binder = binder_of level in
    let binder =
      if binder.Core.visibility = Core.Instance then binder
      else { binder with Core.visibility = Core.Explicit }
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
      (fun (slot, binder, type_) body ->
        Core.Pi (binder, move slot type_, body))
      entries (move total !target)
  in
  let outer = Context.truncate ctx prefix in
  let ill_formed reason =
    Session.fail e token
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
      (Core.short_name (Core.global core p.owner).Core.name)
      e.auxiliaries
  in
  let auxiliary = Session.add_function e outer name auxiliary_type in
  Session.Ids.replace e.with_parents auxiliary p.owner;
  (* The clause body: the auxiliary function applied to the abstracted values. *)
  let variable level = Core.Var (size - 1 - level) in
  let call = ref (Core.Def auxiliary) in
  let apply argument = call := Core.App (!call, argument) in
  for level = 0 to prefix - 1 do
    apply (variable level)
  done;
  List.iter (fun level -> apply (variable level)) first;
  Array.iter
    (fun item ->
      apply
        (if item.item_binder.irrelevant then
           Core.App (Core.Def Core.erased, item.item_term)
         else item.item_term);
      match item.item_equation with
      | Plain -> ()
      | Bound_equation _ -> (
          match Session.builtin e "REFL" with
          | Some refl -> apply (Core.Con refl)
          | None -> raise (Core.Internal "REFL builtin"))
      | Rewrite_equation (proof, _, _) -> apply proof)
    items;
  List.iter (fun level -> apply (variable level)) second;
  (* The auxiliary function's own context: its parameters, then one defined
     slot for every parent slot that has a definition. *)
  let inner = ref outer in
  let type_ = ref (Core.global core auxiliary).Core.type_value in
  for slot = 0 to prefix - 1 do
    type_ :=
      Session.instantiate_pi e !type_
        (Context.slot_value e.Session.core outer slot)
  done;
  for slot = prefix to total - 1 do
    match Core.force core !type_ with
    | Core.VPi (binder, domain, closure) ->
        let variable = Core.VRigid (!inner.Context.level, []) in
        let name =
          match capture with
          | Some (level, name) when of_parent.(level) = slot -> name
          | _ -> ""
        in
        inner := Session.bind e !inner name binder domain;
        type_ := Core.instantiate core closure variable
    | _ -> raise (Core.Internal "auxiliary telescope")
  done;
  let telescope = !inner in
  let transport_env =
    List.mapi
      (fun index value ->
        let level = size - 1 - index in
        if level < prefix then value
        else if of_parent.(level) >= 0 then
          { Core.operand_raw = Core.VRigid (of_parent.(level), []) }
        else { Core.operand_raw = Core.zero_level })
      ctx.env
  in
  let transport value = Core.eval core transport_env (quote_here value) in
  let definitions = ref [] in
  let ill_typed = ref [] in
  let exposed_level level =
    List.exists (fun exposed -> exposed.Session.exposed_slot = level) p.exposed
  in
  List.iter
    (fun level ->
      if not (is_bound level) then (
        let value = transport (Context.slot_value e.Session.core ctx level) in
        let position = transport (Context.slot_type ctx level) in
        (* A constructor field that is a pattern variable stands for that
           variable at its abstracted type. Any other position keeps the
           type it has in the parent clause, as Agda's with-function patterns
           do. If the parent named it while its variable's abstracted type
           differs, the name is ill-typed after the abstraction. *)
        let type_ =
          match
            Core.force core (Context.slot_value e.Session.core ctx level)
          with
          | Core.VRigid (variable, [])
            when variable >= prefix && is_bound variable ->
              let own = Context.slot_type !inner of_parent.(variable) in
              if not (exposed_level level || exposed_level variable) then own
              else (
                if not (Core.convertible core !inner.Context.level position own)
                then ill_typed := !inner.Context.level :: !ill_typed;
                position)
          | _ -> position
        in
        definitions :=
          Core.quote core !inner.Context.level value :: !definitions;
        of_parent.(level) <- !inner.Context.level;
        inner := Session.define e !inner "" (binder_of level) type_ value))
    own;
  let boundaries =
    match faces with
    | [] -> []
    | _ ->
        let _, args = Core.spine_view [] !call in
        let actual =
          List.rev_map
            (fun arg -> { Core.operand_raw = Session.eval e ctx arg })
            args
        in
        let endpoint (original, abstracted) =
          let term = move total !abstracted in
          if
            not
              (Core.convertible core size (Core.eval core actual term) original)
          then
            Session.unsupported e token
              "a path endpoint changed by with abstraction";
          Session.eval e telescope term
        in
        List.map
          (fun (slot, left, right) ->
            {
              Session.interval_slot = of_parent.(slot);
              Session.abstracted_at = Some !inner.Context.level;
              Session.at_zero = endpoint left;
              Session.at_one = endpoint right;
            })
          faces
  in
  (* A value abstracted by [with] takes a pattern in every clause below. One
     abstracted by [rewrite] takes none: the only pattern a rewrite has is
     [refl] for its equation, and that is supplied here, not written. *)
  let original =
    List.map
      (fun exposed ->
        {
          exposed with
          Session.exposed_slot = of_parent.(exposed.Session.exposed_slot);
        })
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
                      Session.exposed_slot = slot;
                      Session.exposed_visibility =
                        items.(index).item_binder.visibility;
                      Session.exposed_name = "w";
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
                   Session.name = Session.text e binder;
                   Session.slot = equation_slots.(index);
                   Session.token = binder;
                 };
               ]
           | Plain | Rewrite_equation _ -> [])
         (Array.to_list items))
    @ List.map
        (fun (binding : Session.binding) ->
          { binding with Session.slot = of_parent.(binding.Session.slot) })
        (captures @ p.inherited)
  in
  let rows =
    rows of_parent inherited equation_slots value_slots (List.rev exposed)
  in
  if !ill_typed <> [] then
    List.iter
      (fun row ->
        List.iter
          (fun (binding : Session.binding) ->
            if List.mem binding.Session.slot !ill_typed then
              Session.fail e binding.token
                ("ill-typed pattern after with abstraction: " ^ binding.name))
          row.Session.bindings;
        List.iter
          (fun ((expr : Parse.expr), slot) ->
            if List.mem slot !ill_typed then
              Session.fail e expr.first
                "ill-typed dot pattern after with abstraction")
          row.dots)
      rows;
  let problem =
    {
      Session.ctx = !inner;
      Session.flexible = prefix;
      Session.target = !type_;
      Session.rows;
      Session.exposed;
      Session.inherited;
      Session.owner = auxiliary;
      Session.owner_token = token;
      Session.boundaries;
    }
  in
  e.nesting <- e.nesting + 1;
  let compile () =
    if boundaries = [] then
      Definitions.compile_clause_bodies ~parameters:total
        ~definitions:!definitions e problem
    else Clauses.compile e problem
  in
  let tree =
    if under_field then (
      (* As for a dotted definition, allow irrelevant globals in the
         body without permitting fresh irrelevant pattern variables. *)
      let saved = e.erasing
      and body = e.irrelevant_body in
      e.erasing <- 0;
      e.irrelevant_body <- true;
      Fun.protect
        ~finally:(fun () ->
          e.erasing <- saved;
          e.irrelevant_body <- body)
        compile)
    else compile ()
  in
  e.nesting <- e.nesting - 1;
  (* Branch bodies can solve an inferred result type. Validate the resolved
     telescope before publishing the auxiliary function. *)
  if not checked then (
    Metas.settle e;
    let type_ = Session.quote e outer (Session.eval e outer auxiliary_type) in
    if not (validate type_) then ill_formed "an unsolved metavariable";
    let global = Core.global core auxiliary in
    global.Core.type_ <- Context.close outer type_;
    global.type_value <- Core.eval core [] global.type_);
  Session.install e auxiliary
    (Definitions.close_clause_tree ~parameters:total ~definitions:!definitions
       tree);
  e.group <- (auxiliary, token) :: e.group;
  Core.Body !call
