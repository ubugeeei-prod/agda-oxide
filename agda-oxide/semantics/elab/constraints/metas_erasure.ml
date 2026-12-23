let needs_erasure_check obligation =
  obligation.Session.obligation_mode = Session.Run_time_with_erasure

type erasure_position = Strong | Weak | Undetermined
type erasure_check = Usable | Waiting | Erasure_constraint

let weaken = function Strong -> Weak | position -> position

(* Check the quantity of heads in an inferred solution. Explicit arguments
   are checked during elaboration, but inferred arguments can come from
   unification with a type, where erased names can appear freely. *)
exception Erased_head
exception Erased_variable

(* A lambda may be checked at several expected types. Only opening
   the body at the same rigid level is independent of those types.
   This table belongs to one read of the fixed solution store. *)
let open_erasure_body ?(sharing = false) core table level closure =
  let compute () = Eval.instantiate core closure (Term.VRigid (level, [])) in
  if core.operand_capture <> None || Eval.rewriting_active core then compute ()
  else
    let bucket () =
      (Hashtbl.hash_param 32 32 closure lxor level land 255) lsl 3
    in
    let rec find i limit =
      if i = limit then Null
      else
        match !table.(i) with
        | Null -> Null
        | This (saved, at, bound, body) ->
            if
              at = level
              && (saved == closure
                 (* Reopening a binder can rebuild a prefix of bare
                    variables. Require the same code, every rigid level
                    and the identical remainder of the environment. *)
                 || sharing
                    && saved.Term.body == closure.Term.body
                    && Eval.Recent.same_variables 24 saved.env closure.env)
              && bound <= core.max_depth - core.depth - 256
            then (
              Term.tick core;
              core.scope.depth_bound <-
                max core.scope.depth_bound (core.depth + bound);
              This body)
            else find (i + 1) limit
    in
    let first = if Array.length !table = 0 then -1 else bucket () in
    match if first < 0 then Null else find first (first + 8) with
    | This body -> body
    | Null ->
        let before = core.fuel in
        let body = compute () in
        let cost = before - core.fuel in
        if cost >= 256 || (sharing && cost > 0) then (
          let first =
            if first >= 0 then first
            else (
              table := Array.make 2048 Null;
              bucket ())
          in
          let bound = max 255 (core.scope.depth_bound - core.depth) in
          Array.blit !table first !table (first + 1) 7;
          !table.(first) <- This (closure, level, bound, body));
        body

(* A completed visit only consults a local slot for its quantity and
   type. Compare the short suffix containing every such read. *)
let same_erasure_scope (a : Context.t) (b : Context.t) slot =
  let rec same i =
    i = a.level
    || (Context.slot_binder a i).Term.erased
       = (Context.slot_binder b i).Term.erased
       && Context.slot_type a i == Context.slot_type b i
       && same (i + 1)
  in
  a == b
  || a.level = b.level
     && (slot = max_int
        || (slot >= 0 && slot < a.level && a.level - slot <= 8 && same slot))

let solution_erasure ~index (e : Session.state) ctx position expected solution =
  let core = e.core in
  (* Record the lowest local slot read by a completed visit. At equal
     depths sibling scopes differ only in slots introduced since entry.
     A hit must propagate its reads to all enclosing visits. *)
  let outer = ctx.Context.level and lowest = ref max_int in
  let status = ref Usable in
  let wait () = if !status = Usable then status := Waiting in
  let depth = Term.depth core in
  let name ~position id =
    if Session.Ids.mem e.session.erased id then
      match position with
      | Strong -> raise Erased_head
      | Weak -> status := Erasure_constraint
      | Undetermined -> wait ()
  in
  (* A solution is a graph. Reuse completed visits only within this
     check, where the store is fixed and the status only becomes more
     restrictive. Constructors and lambdas also inspect the expected
     type. A full bucket evicts its oldest entry. *)
  let openings = ref [||] in
  let visits = ref 0 and seen = ref [||] in
  let rec lookup ctx position value target key limit =
    match !seen.(key) with
    | Some (scope, mode, prior, saved, slot)
      when saved == value && mode = position
           && same_erasure_scope scope ctx slot
           && Option.equal ( == ) prior target ->
        slot
    | _ when key + 1 < limit -> lookup ctx position value target (key + 1) limit
    | _ -> -1
  in
  let rec check ctx ~position expected value =
    Term.tick core;
    Term.enter core;
    let value = Eval.force core value in
    incr visits;
    if !visits < 1024 || core.operand_capture <> None then
      descend ctx ~position expected value
    else (
      if Array.length !seen = 0 then seen := Array.make 8192 None;
      (* Deeply nested uses of the same constructor collide on short
         prefixes. Once a walk is large, probe up to sixteen adjacent
         slots in the same table. Every hit still checks the full key. *)
      (* Protect completed branches from collisions before admitting
         cheap lambda openings. The two tables have different costs. *)
      let width = if !visits < 16384 then 1 else 16 in
      let key =
        if width = 1 then Hashtbl.hash value land (Array.length !seen - 1)
        else
          (Hashtbl.hash_param 32 32 value land ((Array.length !seen lsr 4) - 1))
          lsl 4
      in
      let target =
        match value with Term.VCon _ | Term.VLam _ -> expected | _ -> None
      in
      let prior = lookup ctx position value target key (key + width) in
      if prior >= 0 then lowest := min !lowest prior
      else
        let before = !visits and saved = !lowest in
        lowest := max_int;
        descend ctx ~position expected value;
        (* A binder opened by this visit belongs to its own subterm. *)
        let slot = if !lowest < ctx.level then !lowest else max_int in
        lowest := min saved slot;
        (* Reserve half of each wide bucket for costly subgraphs. A
           stream of leaves must not evict their completed parents. *)
        let key, count =
          if width = 1 then (key, 1)
          else if !visits - before >= 128 then (key, 8)
          else (key + 8, 8)
        in
        for i = count - 1 downto 1 do
          !seen.(key + i) <- !seen.(key + i - 1)
        done;
        !seen.(key) <- Some (ctx, position, target, value, slot));
    Term.restore_depth core (Term.depth core - 1)
  and descend ctx ~position expected value =
    match value with
    | Term.VCall _ | Term.VPending _ | Term.VField_transport _ -> assert false
    | Term.VDef (id, _) when id = Term.erased -> ()
    | Term.VDef (id, spine) ->
        name ~position id;
        let global = Term.global core id in
        let position =
          match global.Term.definition with
          | Term.Datatype _ -> position
          | _ -> weaken position
        in
        check_spine ctx ~position
          (Term.VDef (id, []))
          (Some global.type_value) (List.rev spine)
    | Term.VBlocked (id, spine, blocker) ->
        let position =
          if blocker = Term.rigid then position else Undetermined
        in
        name ~position id;
        check_spine ctx ~position:(weaken position)
          (Term.VBlocked (id, [], blocker))
          (Some (Term.global core id).Term.type_value) (List.rev spine)
    | Term.VCon (id, fields) as constructor -> (
        name ~position id;
        let info = Session.constructor_of e id in
        let signature = (Term.global core id).Term.type_value in
        let check_fields type_ =
          check_spine ctx ~position
            (Term.VCon (id, []))
            type_
            (List.rev_map (fun field -> Term.EApp field) fields)
        in
        if info.Term.parameters = 0 then check_fields (Some signature)
        else
          match Option.map (Eval.force core) expected with
          | Some (Term.VPi (binder, domain, closure))
            when List.compare_length_with fields info.fields < 0 ->
              (* Eta-expand a partial constructor under the expected
                 binder. Its result exposes the parameters needed to
                 check the quantities of the already supplied fields. *)
              let x = Term.VRigid (ctx.Context.level, []) in
              check
                (Session.bind e ctx binder.name binder domain)
                ~position
                (Some (Eval.instantiate core closure x))
                (Eval.apply core constructor x)
          | Some (Term.VDef (data, spine)) when data = info.datatype ->
              check_fields
                (Some
                   (List.fold_left (Session.instantiate_pi e) signature
                      (Context.take info.parameters
                         (Session.arguments_of_spine e spine))))
          | _ ->
              (* Under an unsolved family we may not know the field
                 types, but the declared telescope still determines
                 their quantities. Check all runtime fields. *)
              let rec visit skip ty fields =
                Term.tick core;
                match (fields, ty) with
                | [], _ -> ()
                | _, Term.Pi (_, _, body) when skip > 0 ->
                    visit (skip - 1) body fields
                | field :: rest, Term.Pi (binder, _, body) ->
                    if not binder.erased then
                      check ctx ~position:Undetermined None
                        (Eval.force_operand core field);
                    visit 0 body rest
                | _ ->
                    List.iter
                      (fun field ->
                        check ctx ~position:Undetermined None
                          (Eval.force_operand core field))
                      fields
              in
              visit info.parameters (Term.global core id).type_
                (List.rev fields))
    | Term.VRigid (level, spine) ->
        if level >= outer then lowest := min !lowest level;
        let type_ =
          if level >= 0 && level < ctx.Context.level then (
            if (Context.slot_binder ctx level).Term.erased then
              raise Erased_variable;
            Some (Context.slot_type ctx level))
          else None
        in
        check_spine ctx ~position:(weaken position)
          (Term.VRigid (level, []))
          type_ (List.rev spine)
    | Term.VLam (binder, closure) ->
        let domain, body_type =
          match Option.map (Eval.force core) expected with
          | Some (Term.VPi (_, domain, body)) ->
              ( domain,
                Some (Eval.instantiate core body (Term.VRigid (ctx.level, [])))
              )
          | _ -> (Term.VDef (Term.erased, []), None)
        in
        let body =
          open_erasure_body ~sharing:(!visits >= 65536) core openings ctx.level
            closure
        in
        check
          (Session.bind e ctx binder.Term.name binder domain)
          ~position body_type body
    | Term.VPi (binder, domain, closure) ->
        if not binder.Term.erased then
          check ctx
            ~position:(if binder.irrelevant then weaken position else position)
            None domain;
        let body =
          Eval.instantiate core closure (Term.VRigid (ctx.level, []))
        in
        (* The codomain may depend on its own erased input. It remains
           part of the inferred type, so erased names captured from the
           surrounding context must still pass the ordinary checks. *)
        let local =
          if binder.erased then { binder with erased = false } else binder
        in
        check (Session.bind e ctx binder.name local domain) ~position None body
    | Term.VFlex (meta, spine) ->
        (* A run-time hole already has a pending quantity check. Check
           its actual arguments here and leave the solution to that
           original obligation. A compile-time hole has no such guard. *)
        if
          index
          && List.exists
               (fun obligation ->
                 needs_erasure_check obligation
                 &&
                 match obligation.Session.obligation_meta with
                 | Term.VFlex (id, _) -> id = meta
                 | _ -> false)
               e.obligations
        then
          check_spine ctx ~position
            (Term.VFlex (meta, []))
            None (List.rev spine)
        else if not (Term.meta_frozen core meta) then wait ()
    | Term.VSort
        (Term.VUniverse level | Term.VProposition level | Term.VStrict level) ->
        check ctx ~position None level
    | Term.VLevel (_, atoms) ->
        List.iter (fun (atom, _) -> check ctx ~position None atom) atoms
    | Term.VSort _ | Term.VLit _ -> ()
  and check_spine ctx ~position head type_ = function
    | [] -> ()
    | Term.EApp argument :: rest -> (
        let argument = Eval.force_operand e.core argument in
        Term.tick core;
        match Option.map (Eval.force core) type_ with
        | Some (Term.VPi (binder, domain, codomain)) ->
            if not binder.Term.erased then
              check ctx
                ~position:
                  (if binder.irrelevant then weaken position else position)
                (Some domain) argument;
            if rest <> [] then
              check_spine ctx ~position
                (Eval.apply core head argument)
                (Some (Eval.instantiate core codomain argument))
                rest
        | _ ->
            check ctx ~position:Undetermined None argument;
            check_spine ctx ~position head None rest)
    | (Term.EProj (_, projection) as field) :: rest ->
        Term.tick core;
        name ~position projection;
        if rest <> [] then
          let type_ =
            Option.bind type_ (fun type_ ->
                Session.spine_type e type_ head [ field ])
          in
          check_spine ctx ~position (Eval.apply_elim core head field) type_ rest
  in
  Fun.protect
    ~finally:(fun () -> Term.restore_depth core depth)
    (fun () -> check ctx ~position (Some expected) solution);
  !status

(* A partial definition can mention erased locals even when its body
   uses none of them. Try one more argument beneath a short lambda
   prefix. Only replace an unrestricted solution in its original
   context, after checking conversion and the new body's quantity. *)
let reduce_partial_solution (e : Session.state) obligation position solution =
  let st = e.core and ctx = obligation.Session.obligation_ctx in
  let rec expand id level expected value =
    Term.tick st;
    match Eval.force st expected with
    | Term.VPi (binder, _, body) -> (
        let point = Term.VRigid (level, []) in
        match Eval.force st value with
        | Term.VLam (arg, closure) when level - ctx.level < 8 ->
            Term.Lam
              ( arg,
                expand id (level + 1)
                  (Eval.instantiate st body point)
                  (Eval.instantiate st closure point) )
        | Term.VDef (fn, _) as head
          when fn >= 0
               && fn < st.scope.completed_globals
               && not (Session.Ids.mem e.session.erased fn) -> (
            match (Term.global st fn).definition with
            | Term.Function { tree = Some _; builtin = None; _ } ->
                let result = Eval.force st (Eval.apply st head point) in
                Term.Lam (binder, Rename.rename_full st id (level + 1) result)
            | _ -> raise Exit)
        | _ -> raise Exit)
    | _ -> raise Exit
  in
  match obligation.obligation_meta with
  | Term.VFlex (id, spine)
    when Term.meta_solved st id
         && (not (Term.meta_frozen st id || st.metas.(id).kept))
         && st.operand_capture = None && st.solution_trail = None
         && (not (Eval.rewriting_active st))
         && Rename.full_context ctx.level (Eval.observed_spine st spine) -> (
      let depth = Term.depth st in
      try
        let ty = obligation.obligation_type in
        let body = expand id ctx.level ty solution in
        let candidate = Session.eval e ctx body in
        solution_erasure ~index:false e ctx position ty candidate = Usable
        && Unify.convertible st ctx.level candidate solution
        && Unify.install st id ctx.level body
      with Exit | Erased_variable | Erased_head ->
        Term.restore_depth st depth;
        false)
  | _ -> false

let check_runtime_solution e obligation solution =
  let ctx = obligation.Session.obligation_ctx in
  let position = if obligation.obligation_irrelevant then Weak else Strong in
  try
    solution_erasure ~index:false e ctx position obligation.obligation_type
      solution
  with
  | Erased_variable
  when reduce_partial_solution e obligation position solution
  ->
    Usable

let usable_index_solution ?expected e ctx slot value =
  e.Session.compile_time > 0
  || (not (Options.erasure e.options))
  || (Context.slot_binder ctx slot).Term.erased
  ||
  try
    let type_ =
      match expected with Some t -> t | None -> Context.slot_type ctx slot
    in
    solution_erasure ~index:true e ctx Strong type_ value = Usable
  with Erased_head | Erased_variable -> false
