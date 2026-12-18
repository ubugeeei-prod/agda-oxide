let free_levels, same_shifted, replace, relevel =
  Abstraction_terms.(free_levels, same_shifted, replace, relevel)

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

(* PLFA's equality has no level argument. Check both complete types
   before building a three-argument equation. Primitives still require
   the universe-polymorphic shape checked by Session.standard_equality. *)
let small_equality e equality =
  let core = e.Session.core in
  let data = Term.datatype_info core equality in
  match Session.builtin e "REFL" with
  | Some refl
    when (not data.Term.record) && data.parameters = 2 && data.indices = 1
         && data.constructors = [| refl |] ->
      let info = Term.constructor_info core refl in
      let hidden name domain body =
        Term.Pi
          ( { (Term.explicit name) with Term.visibility = Term.Implicit },
            domain,
            body )
      in
      let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
      let relation =
        hidden "A" set
          (Term.Pi
             ( Term.explicit "x",
               Term.Var 0,
               Term.Pi (Term.explicit "y", Term.Var 1, set) ))
      in
      let reflexivity =
        hidden "A" set
          (hidden "x" (Term.Var 0)
             (List.fold_left
                (fun fn arg -> Term.App (fn, arg))
                (Term.Def equality)
                [ Term.Var 1; Term.Var 0; Term.Var 0 ]))
      in
      let has_type id expected =
        Unify.convertible core 0 (Term.global core id).Term.type_value
          (Eval.eval core [] expected)
      in
      info.Term.datatype = equality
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
let abstract ?(inline_count = 0) ?(captures = []) ?capture ?(arguments = [])
    (e : Session.state) (p : Session.problem) ctx token (items : item list) rows
    =
  let core = e.core in
  let size = ctx.Context.level in
  let replace = replace e and same_shifted = same_shifted e in
  (* An irrelevant projection makes the parent's variables available
     here. The generated with-function can use that evidence, but its
     patterns must introduce new variables at their own relevance. *)
  let under_field =
    e.erasing > 0 && e.active_copatterns <> []
    && Session.Ids.mem e.session.irrelevant p.owner
  in
  let ctx =
    if under_field then (
      Term.charge core size;
      let inherit_binder (binder : Term.binder) =
        if binder.irrelevant then { binder with Term.irrelevant = false }
        else binder
      in
      { ctx with Context.binders = List.map inherit_binder ctx.binders })
    else ctx
  in
  let prefix = p.flexible in
  let count = List.length items in
  let items = Array.of_list items in
  let quote_here value = Eval.quote core size value in
  let own = List.init (size - prefix) (fun offset -> prefix + offset) in
  let is_bound level = List.nth ctx.bound (size - 1 - level) in
  let own_bound = List.filter is_bound own in
  let types = Array.make size (Term.Var 0) in
  List.iter
    (fun level -> types.(level) <- quote_here (Context.slot_type ctx level))
    own_bound;
  let target = quote_here p.target in
  let target =
    match (e.point_split, Term.spine_view [] target) with
    | ( Some
          {
            Session.owner_id = owner;
            Session.data_id = data;
            Session.arity = count;
            Session.points;
          },
        (Term.Def path, [ level; family; x; y ]) )
      when Session.builtin e "PATHP" = Some path ->
        let endpoint term =
          match Term.spine_view [] term with
          | Term.Def id, args when id = owner && List.length args = count -> (
              match
                Session.point_with e owner data (Array.get points)
                  (List.rev args)
              with
              | Some (env, body) -> Quotation.substitute core env body
              | None -> term)
          | _ -> term
        in
        List.fold_left
          (fun f arg -> Term.App (f, arg))
          (Term.Def path)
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
  (* Transport referenced proofs through fresh helper arguments.
     Unaffected arguments keep their original positions and types. *)
  let transport ((level, _) as capture) =
    Term.tick core;
    let type_ = quote_here (Context.slot_type ctx level) in
    let marker = Term.Var (-1) in
    let replaced =
      match items.(0).item_equation with
      | Rewrite_equation _ ->
          replace needles.(0) marker 0
            (replace equation_terms.(0).(2) marker 0 type_)
      | Plain | Bound_equation _ ->
          Array.fold_left
            (fun term needle -> replace needle marker 0 term)
            type_ needles
    in
    if same_shifted 0 0 type_ replaced then None
    else (
      types.(level) <- type_;
      Some capture)
  in
  let transported =
    match (capture, items) with
    | Some proof, _ -> Option.to_list (transport proof)
    | None, [| { item_equation = Rewrite_equation _; _ } |] ->
        (* Later evidence mentions the rigid variable behind a pattern alias.
           Relevel that variable so dependent proofs follow the same rewrite. *)
        let original ((level, name) as argument) =
          Term.tick core;
          if is_bound level then argument
          else
            match Eval.force core (Context.slot_value core ctx level) with
            | Term.VRigid (slot, []) when slot < prefix && is_bound slot ->
                (slot, name)
            | _ -> argument
        in
        let by_slot (a, _) (b, _) = Int.compare a b in
        List.filter_map transport
          (List.sort_uniq by_slot (List.map original arguments))
    | None, _ -> List.filter_map transport (List.sort_uniq compare arguments)
  in
  let bound = List.rev_append (List.map fst transported) own_bound in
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
  let later = List.filter (fun level -> not (List.mem level !needed)) bound in
  let second = sort later in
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
    let apply argument function_ = Term.App (function_, argument) in
    let proposition =
      let id = Lazy.force equality in
      let relation =
        if (Term.datatype_info core id).parameters = 2 then Term.Def id
        else apply universe (Term.Def id)
      in
      relation |> apply carrier |> apply left |> apply right
    in
    equation_types.(index) <- Some proposition
  in
  for index = count - 1 downto 0 do
    let needle = needles.(index) in
    let placeholder = Term.Var (-1 - index) in
    let substitute =
      match items.(index).item_equation with
      | Plain | Bound_equation _ -> replace needle placeholder 0
      | Rewrite_equation _ ->
          (* Abstract the proof before its left endpoint, which may itself
             occur inside the proof. The second block of placeholders names
             the equation slots matched by refl. *)
          let proof = equation_terms.(index).(2) in
          let equation = Term.Var (-1 - count - index) in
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
      if binder.visibility = Term.Instance then binder
      else { binder with Term.visibility = Term.Explicit }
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
                 [ (equation_slots.(index), Term.explicit "eq", type_) ]
             | None -> [])))
    @ List.map parameter second
  in
  let auxiliary_type =
    List.fold_right
      (fun (slot, binder, type_) body ->
        Term.Pi (binder, move slot type_, body))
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
      (Term.short_name (Term.global core p.owner).Term.name)
      e.auxiliaries
  in
  let auxiliary = Session.add_function e outer name auxiliary_type in
  Session.Ids.replace e.with_parents auxiliary p.owner;
  (* A with-function implements its parent's clauses. Seal it before
     compiling those clauses so nested with-functions inherit the same
     restriction and no branch can expose a NON_TERMINATING body. *)
  (match Session.Ids.find_opt e.session.seals p.owner with
  | Some ({ Session.owner = Session.Non_terminating; _ } as seal) ->
      Session.withhold e auxiliary seal
  | _ -> ());
  (* The clause body: the auxiliary function applied to the abstracted values. *)
  let variable level = Term.Var (size - 1 - level) in
  let call = ref (Term.Def auxiliary) in
  let apply argument = call := Term.App (!call, argument) in
  for level = 0 to prefix - 1 do
    apply (variable level)
  done;
  List.iter (fun level -> apply (variable level)) first;
  Array.iter
    (fun item ->
      apply
        (if item.item_binder.irrelevant then
           Term.App (Term.Def Term.erased, item.item_term)
         else item.item_term);
      match item.item_equation with
      | Plain -> ()
      | Bound_equation _ -> (
          match Session.builtin e "REFL" with
          | Some refl -> apply (Term.Con refl)
          | None -> raise (Term.Internal "REFL builtin"))
      | Rewrite_equation (proof, _, _) -> apply proof)
    items;
  List.iter (fun level -> apply (variable level)) second;
  (* The auxiliary function's own context: its parameters, then one defined
     slot for every parent slot that has a definition. *)
  let inner = ref outer in
  let type_ = ref (Term.global core auxiliary).Term.type_value in
  for slot = 0 to prefix - 1 do
    type_ :=
      Session.instantiate_pi e !type_ (Context.slot_value e.core outer slot)
  done;
  for slot = prefix to total - 1 do
    match Eval.force core !type_ with
    | Term.VPi (binder, domain, closure) ->
        let variable = Term.VRigid (!inner.Context.level, []) in
        let name =
          match
            List.find_opt
              (fun (level, _) -> of_parent.(level) = slot)
              transported
          with
          | Some (_, name) -> name
          | None -> ""
        in
        inner := Session.bind e !inner name binder domain;
        type_ := Eval.instantiate core closure variable
    | _ -> raise (Term.Internal "auxiliary telescope")
  done;
  let telescope = !inner in
  let transport_env =
    List.mapi
      (fun index value ->
        let level = size - 1 - index in
        if level < prefix then value
        else if of_parent.(level) >= 0 then
          { Term.operand_raw = Term.VRigid (of_parent.(level), []) }
        else { Term.operand_raw = Term.zero_level })
      ctx.env
  in
  let transport value = Eval.eval core transport_env (quote_here value) in
  let definitions = ref [] in
  let ill_typed = ref [] in
  let exposed_level level =
    List.exists (fun exposed -> exposed.Session.exposed_slot = level) p.exposed
  in
  List.iter
    (fun level ->
      if not (is_bound level) then (
        let value = transport (Context.slot_value e.core ctx level) in
        let position = transport (Context.slot_type ctx level) in
        (* A constructor field that is a pattern variable stands for that
           variable at its abstracted type. Any other position keeps the
           type it has in the parent clause, as Agda's with-function patterns
           do. If the parent named it while its variable's abstracted type
           differs, the name is ill-typed after the abstraction. *)
        let type_ =
          match Eval.force core (Context.slot_value e.core ctx level) with
          | Term.VRigid (variable, [])
            when variable >= prefix && is_bound variable ->
              let own = Context.slot_type !inner of_parent.(variable) in
              if not (exposed_level level || exposed_level variable) then own
              else (
                if
                  not (Unify.convertible core !inner.Context.level position own)
                then ill_typed := !inner.Context.level :: !ill_typed;
                position)
          | _ -> position
        in
        definitions :=
          Eval.quote core !inner.Context.level value :: !definitions;
        of_parent.(level) <- !inner.Context.level;
        inner := Session.define e !inner "" (binder_of level) type_ value))
    own;
  let boundaries =
    match faces with
    | [] -> []
    | _ ->
        let _, args = Term.spine_view [] !call in
        let actual =
          List.rev_map
            (fun arg -> { Term.operand_raw = Session.eval e ctx arg })
            args
        in
        let endpoint (original, abstracted) =
          let term = move total !abstracted in
          if
            not
              (Unify.convertible core size
                 (Eval.eval core actual term)
                 original)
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
  (* Nested with-clauses also need the refined slot of each proof
     transported by a rewrite, ahead of the original enclosing slot. *)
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
           | Rewrite_equation _ ->
               List.map
                 (fun (level, name) ->
                   { Session.name; slot = of_parent.(level); token })
                 transported
           | Plain -> [])
         (Array.to_list items))
    @ List.map
        (fun (binding : Session.binding) ->
          { binding with Session.slot = of_parent.(binding.slot) })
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
            if List.mem binding.slot !ill_typed then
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
    if boundaries = [] then (
      let tree =
        Definitions.compile_clause_bodies ~parameters:total
          ~definitions:!definitions e problem
      in
      (* As for a written function, a with-clause that coverage excludes
         is still checked under its own patterns. *)
      Definitions.check_unreachable_clauses ~postpone:false e problem;
      tree)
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
    let global = Term.global core auxiliary in
    global.Term.type_ <- Context.close outer type_;
    global.type_value <- Eval.eval core [] global.type_);
  Session.install e auxiliary
    (Definitions.close_clause_tree ~parameters:total ~definitions:!definitions
       tree);
  e.group <- (auxiliary, token) :: e.group;
  Term.Body !call
