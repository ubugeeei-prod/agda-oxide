(* A flexible domain can suspend comparison of the whole function
   type. Its result can already exclude an arrow when the other
   side is a bare parameter. Inspect only the first codomain. *)
let result_conflict st (q : Term.postponed) =
  match (Eval.force st q.left, Eval.force st q.right) with
  | Term.VPi (_, _, x), Term.VPi (_, _, y) -> (
      let body b =
        Eval.force st (Eval.instantiate st b (Term.VRigid (q.level, [])))
      in
      match (body x, body y) with
      | Term.VPi _, Term.VRigid (_, []) | Term.VRigid (_, []), Term.VPi _ ->
          true
      | Term.VPi _, Term.VFlex (id, []) | Term.VFlex (id, []), Term.VPi _ ->
          Term.meta_frozen st id
      | _ -> false)
  | _ -> false

let awake (e : Session.state) blockers equation =
  match List.assq_opt equation blockers with
  | Some metas when List.exists (Term.meta_solved e.core) metas ->
      if
        (not equation.Term.guarded)
        && e.core.operand_capture = None
        && Options.cubical e.options <> `None
        && (not (Eval.rewriting_active e.core))
        && result_conflict e.core equation
      then raise Term.Mismatch;
      true
  | _ -> false

(* In a telescope of plain written levels there are no inferred
   dependencies to distinguish from the written parameters. *)
let rec written_levels e levels instances =
  match (levels, instances) with
  | [], [] -> true
  | ( (id, _, Term.VDef (head, [])) :: levels,
      (_, Term.VFlex (written, _), _) :: instances ) ->
      Term.tick e.Session.core;
      head = Term.level_type && id = written
      && (not (Term.meta_solved e.core id))
      && written_levels e levels instances
  | _ -> false

let freeze_parameters (e : Session.state) (g : Session.generalization) protect =
  let core = e.core in
  match List.fold_left protect [] g.instances with
  | [] -> false
  | exception Exit -> false
  | ids ->
      (* Do not specialize an unrelated open parameter. *)
      let ready (id, _, type_) =
        Term.tick core;
        Term.meta_solved core id
        ||
        match type_ with
        | Term.VDef (head, []) when head = Term.level_type -> true
        | _ ->
            List.exists
              (fun written ->
                Term.tick core;
                id = written)
              ids
      in
      List.for_all ready g.created
      &&
      (List.iter (Term.freeze_meta core) ids;
       true)

(* A written type, family or binary relation has no instance fields.
   Protect both the variable and its result level. A level introduced
   for the inferred domain of a family may still depend on an earlier
   projection, so leave it for ordinary generalization. *)
let family_parameters (e : Session.state) (g : Session.generalization) =
  let core = e.core in
  let protect acc (_, variable, type_) =
    Term.tick core;
    let rec result slot ty =
      match Eval.force core ty with
      | Term.VPi ({ visibility = Term.Explicit; _ }, _, body) when slot < 2 ->
          result (slot + 1)
            (Eval.instantiate core body (Term.VRigid (slot, [])))
      | other -> other
    in
    let type_ = result 0 type_ in
    match (variable, type_) with
    | Term.VFlex (id, []), Term.VSort (Term.VUniverse (Term.VFlex (level, [])))
      when (not (Term.meta_solved core id || Term.meta_solved core level))
           && List.exists
                (fun (candidate, _, ty) ->
                  Term.tick core;
                  candidate = level
                  &&
                  match ty with
                  | Term.VDef (head, []) -> head = Term.level_type
                  | _ -> false)
                g.created ->
        id :: level :: acc
    | _ -> raise_notrace Exit
  in
  freeze_parameters e g protect

let non_eta_record e = function
  | Term.VDef (head, _) when head >= 0 -> (
      match Session.datatype_of e head with
      | Some { defined = true; record = true; eta = false; _ } -> true
      | _ -> false)
  | _ -> false

let written_record (e : Session.state) (g : Session.generalization) id =
  List.exists
    (fun (_, value, ty) ->
      Term.tick e.core;
      match value with
      | Term.VFlex (m, []) when m = id ->
          non_eta_record e (Eval.force e.core ty)
      | _ -> false)
    g.instances

(* A non-eta record contributes no local instance fields. A parameter
   whose type is a direct projection of such a record is abstract too.
   Keep written parameters rigid during action lookup, leaving inferred
   universe parameters available to the remaining signature. *)
let record_parameters (e : Session.state) (g : Session.generalization) =
  let core = e.core in
  let protect ids (_, value, ty) =
    Term.tick core;
    match value with
    | Term.VFlex (id, []) when not (Term.meta_solved core id) -> (
        match Eval.force core ty with
        | Term.VFlex (m, [ Term.EProj _ ]) when written_record e g m ->
            id :: ids
        | ty when non_eta_record e ty -> id :: ids
        | _ -> raise_notrace Exit)
    | _ -> raise_notrace Exit
  in
  freeze_parameters e g protect

let frozen_levels (e : Session.state) =
  match e.generalizing with
  | Some ({ created = _ :: _; _ } as g) ->
      written_levels e g.created g.instances
      && List.for_all (fun (id, _, _) -> Term.meta_frozen e.core id) g.created
  | _ -> false

let frozen_field (e : Session.state) meta elims =
  Term.meta_frozen e.core meta
  && (not (Eval.rewriting_active e.core))
  &&
  match e.generalizing with
  | Some g when g.outer.level = 0 && e.field_record = None ->
      let rec projected = function
        | Term.EApp _ :: rest ->
            Term.tick e.core;
            projected rest
        | [ Term.EProj _ ] -> true
        | _ -> false
      in
      projected elims && written_record e g meta
  | _ -> false

let freeze (e : Session.state) ~projection (g : Session.generalization) =
  if written_levels e g.created g.instances then (
    List.iter (fun (id, _, _) -> Term.freeze_meta e.core id) g.created;
    true)
  else
    g.outer.level = 0
    && Options.cubical e.options <> `None
    &&
    if projection then family_parameters e g
    else
      e.field_record = None
      && Term.postponed e.core = []
      && (not (Eval.rewriting_active e.core))
      && record_parameters e g

(* A pending equality can already show that a lambda parameter is a
   function. Its type then supplies no instance fields. Compare only
   the same application to bare variables in the same scope. *)
let function_parameter st level meta args =
  let rec same xs ys =
    Term.tick st;
    match (xs, ys) with
    | [], [] -> true
    | ( Term.EApp { operand_raw = Term.VRigid (x, []) } :: xs,
        Term.EApp { operand_raw = Term.VRigid (y, []) } :: ys ) ->
        x = y && same xs ys
    | _ -> false
  in
  st.operand_capture = None
  && (not (Eval.rewriting_active st))
  && List.exists
       (fun (q : Term.postponed) ->
         Term.tick st;
         (not q.guarded) && q.level = level
         &&
         match (Eval.force st q.left, Eval.force st q.right) with
         | Term.VFlex (m, other), Term.VPi _ | Term.VPi _, Term.VFlex (m, other)
           ->
             m = meta && same args other
         | _ -> false)
       st.postponed

(* A generalized signature can leave both levels of a dependent pair
   open in a class argument. Contextual holes are still flexible when
   applied to exactly the local telescope. Keep a waiting candidate
   until the pair's two components have supplied their levels. *)
let contextual_join (st : Term.t) level = function
  | Term.VLevel (0, [ (Term.VFlex (m, xs), 0); (Term.VFlex (n, ys), 0) ])
    when st.call_inference = Term.Lossy
         && st.faces.path < 0 && level > 0 && level <= 64
         && st.operand_capture = None
         && (not (Eval.rewriting_active st))
         && m <> n ->
      let available i =
        Term.meta_birth st i >= st.scope.completed_metas
        && not
             (Term.meta_frozen st i || Term.meta_solved st i
            || st.metas.(i).kept)
      in
      let rec full count = function
        | [] -> count = 0
        | Term.EApp { operand_raw = Term.VRigid (i, []) } :: rest
          when count > 0 && i = count - 1 ->
            Term.tick st;
            full i rest
        | _ -> false
      in
      available m && available n && full level xs && full level ys
  | _ -> false

(* In a chain of instances, an earlier choice can leave a level
   variable inside a join. The following premises determine it. *)
let open_family st level = function
  | Term.EApp operand -> (
      match Eval.force st (Eval.force_operand st operand) with
      | Term.VFlex (m, args) ->
          List.compare_length_with args level > 0 && not (Term.meta_frozen st m)
      | Term.VLevel (_, (_ :: _ :: _ as atoms)) as join ->
          contextual_join st level join
          || List.exists
               (fun (atom, _) ->
                 Term.tick st;
                 match Eval.force st atom with
                 | Term.VFlex (m, []) -> not (Term.meta_frozen st m)
                 | _ -> false)
               atoms
      | Term.VSort (Term.VUniverse u) -> (
          match Eval.force st u with
          | Term.VFlex (m, args) when not (Term.meta_frozen st m) ->
              List.compare_length_with args level < 0
          | _ -> false)
      | _ -> false)
  | Term.EProj _ -> false

(* A function carrier reveals its domain and codomain even when its sort
   exposes only the join of their levels. Use only known small sorts of
   rigid arguments to constrain the candidate's fresh levels. A cumulative
   universe would give a bound instead of an equality. *)
let infer_carrier_level e ctx (argument, level) =
  Term.tick e.Session.core;
  let carrier = Eval.force e.core (Session.eval e ctx argument) in
  let rigid =
    match carrier with
    | Term.VPi ({ visibility = Term.Explicit; _ }, domain, body) -> (
        (* The element of a pointwise notation can itself be a
           predicate. Its sort includes both the domain and Set. *)
        let fixed =
          match Eval.force e.core domain with
          | Term.VRigid (_, []) -> true
          | Term.VFlex (id, []) -> Term.meta_frozen e.core id
          | _ -> false
        in
        fixed
        &&
        match
          Eval.force e.core
            (Eval.instantiate e.core body (Term.VRigid (ctx.Context.level, [])))
        with
        | Term.VSort (Term.VUniverse _) -> true
        | _ -> false)
    | Term.VRigid (_, []) | Term.VSort (Term.VUniverse _) | Term.VFlex (_, [])
      ->
        true
    | Term.VDef (id, _) when id >= 0 -> (
        (* A datatype application can itself live at a join, as in
           [(A ⊎ B) → Set ℓ]. Read its instantiated result sort. *)
        match (Term.global e.core id).definition with
        | Term.Datatype { defined = true; _ } -> true
        | _ -> false)
    | _ -> false
  in
  if rigid then
    match Session.type_of e ctx carrier with
    | Some (Term.VSort (Term.VUniverse actual)) ->
        Unify.equate e.core ctx.level level actual
    | _ -> ()

(* A closed datatype can fix its level before any candidate trial. *)
let infer_class_level e ctx target =
  let st = e.Session.core in
  let constrain level carrier =
    match Eval.force st (Eval.force_operand st level) with
    | Term.VFlex (meta, _) as level when not (Term.meta_frozen st meta) -> (
        match Eval.force st (Eval.force_operand st carrier) with
        | Term.VDef (id, []) when id >= 0 -> (
            match Term.global st id with
            | {
             definition = Term.Datatype _;
             type_value =
               Term.VSort (Term.VUniverse (Term.VLevel (_, []) as actual));
             _;
            } ->
                ignore (Unify.try_equate st ctx.Context.level level actual)
            | _ -> ())
        | _ -> ())
    | _ -> ()
  in
  match target with
  | Term.VDef (head, [ Term.EApp carrier; Term.EApp level ])
    when head >= 0 && st.postponed <> [] && st.operand_capture = None
         && Options.cubical e.options <> `None
         && not (Options.cumulativity e.options || Eval.rewriting_active st)
    -> (
      match (Term.global st head).type_ with
      | Term.Pi
          (_, Term.Def l, Term.Pi (_, Term.Sort (Term.Universe (Term.Var 0)), _))
        when l = Term.level_type ->
          constrain level carrier
      | _ -> ())
  | _ -> ()

(* In the interpretation of a container, comparison sees only the
   shape and the position at a fresh shape. Together these observations
   determine an eta pair. Its type also determines the two levels which
   can occur only under joins in the class. *)
let remember_record records fresh (binder : Term.binder) domain =
  let argument = fresh binder domain in
  (match domain with
  | Term.VDef (id, _) when id >= 0 && binder.visibility = Term.Implicit ->
      records := (argument, domain) :: !records
  | _ -> ());
  argument

let track ~bound records fresh =
  if bound then remember_record records fresh else fresh

let infer_record e (ctx : Context.t) before records equate =
  let st = e.Session.core in
  let rec equations remaining acc pending =
    if pending == before || remaining = 0 then acc
    else
      match pending with
      | [] -> acc
      | (eq : Term.postponed) :: rest ->
          Term.tick st;
          let acc =
            if eq.guarded then acc
            else
              (eq.level, Eval.force st eq.left, Eval.force st eq.right) :: acc
          in
          equations (remaining - 1) acc rest
  in
  let pending = equations 32 [] st.postponed in
  let project depth = function
    | Term.EApp point :: Term.EProj (1, p) :: rest -> (
        match Eval.force st (Eval.force_operand st point) with
        | Term.VRigid (i, []) when i = depth - 1 -> Some (p, rest)
        | _ -> None)
    | _ -> None
  in
  let rec same_inputs xs ys =
    match (xs, ys) with
    | [], [] -> true
    | Term.EApp x :: xs, Term.EApp y :: ys -> (
        Term.tick st;
        match (Eval.force_operand st x, Eval.force_operand st y) with
        | Term.VRigid (a, []), Term.VRigid (b, []) -> a = b && same_inputs xs ys
        | _ -> false)
    | _ -> false
  in
  let check (arg, domain) =
    Term.tick st;
    match (Session.eval e ctx arg, domain) with
    | (Term.VFlex (m, inputs) as input), Term.VDef (data, _)
      when not (Term.meta_solved st m) -> (
        let field i p =
          Session.Ids.find_opt e.session.fields p = Some (data, i)
        in
        let matching owner level (depth, left, right) =
          Term.tick st;
          let matches xs ys =
            match (project depth xs, project depth ys) with
            | Some (p, xs), Some (q, []) ->
                p = q && field 1 p && same_inputs inputs xs
            | _ -> false
          in
          depth = level + 1
          &&
          match (left, right, owner) with
          | Term.VFlex (a, xs), Term.VFlex (b, ys), Term.VFlex (n, [])
          | Term.VFlex (a, xs), Term.VRigid (b, ys), Term.VRigid (n, []) ->
              m = a && b = n && matches xs ys
          | _ -> false
        in
        let solve (level, left, right) =
          Term.tick st;
          match (left, right) with
          | ( Term.VFlex (a, Term.EProj (0, p) :: xs),
              Term.VFlex (b, [ Term.EProj (0, q) ]) )
            when m = a && p = q && field 0 p && same_inputs inputs xs
                 && Term.meta_frozen st b ->
              Some (level, Term.VFlex (b, []))
          | ( Term.VFlex (a, Term.EProj (0, p) :: xs),
              Term.VRigid (b, [ Term.EProj (0, q) ]) )
            when m = a && p = q && field 0 p && same_inputs inputs xs && b >= 0
                 && b < ctx.level ->
              Some (level, Term.VRigid (b, []))
          | _ -> None
        in
        match (List.find_map solve pending, Session.datatype_of e data) with
        | ( Some (level, owner),
            Some ({ record = true; eta = true; defined = true; _ } as info) )
          when (Session.constructor_of e info.constructors.(0)).fields = 2
               && List.exists (matching owner level) pending -> (
            match Session.type_of e ctx owner with
            | Some (Term.VDef (id, _) as actual) when id = data ->
                equate domain actual;
                equate input owner
            | _ -> ())
        | _ -> ())
    | _ -> ()
  in
  List.iter check records

let complete_records e ctx before records equate =
  if
    records <> []
    && e.Session.core.postponed != before
    && Options.cubical e.options <> `None
    && e.core.operand_capture = None
    && not (Options.cumulativity e.options || Eval.rewriting_active e.core)
  then infer_record e ctx before records equate

(* Pending levels on a record can distinguish a single specialised
   method from incoherent defaults. They cannot settle an overlap
   between two coherent record methods. *)
let permits_ranking e incoherent rankable goal candidates =
  Option.fold ~none:false ~some:( ! ) rankable
  &&
  match goal with
  | Term.VDef (_, [ _; Term.EApp carrier; _ ]) -> (
      let st = e.Session.core in
      match Eval.force st (Eval.force_operand st carrier) with
      | Term.VPi _ -> true
      | Term.VDef _ ->
          let rec unique seen = function
            | [] -> seen
            | c :: rest ->
                Term.tick st;
                if incoherent c then unique seen rest
                else (not seen) && unique true rest
          in
          unique false candidates
      | _ -> false)
  | _ -> false

(* The first level of [C {u} (A : Set u) ...] is determined by A.
   For functions and matching record types the carrier sorts can
   leave a pending level equation after matching the carriers.
   Under additional binders the method level may also be a join
   waiting on an outer index. Only rank such trials when the index
   is an open prefix and the join uses outer variables and newer
   holes applied to the full context. Commit still checks both levels. *)
let carrier_join e ~first level before result goal =
  let st = e.Session.core in
  let matching_carriers x y =
    let force op = Eval.force st (Eval.force_operand st op) in
    match (force x, force y) with
    | Term.VPi _, Term.VPi _ -> true
    | (Term.VDef (a, _) as l), (Term.VDef (b, _) as r) when a = b && a >= 0 -> (
        match Session.datatype_of e a with
        | Some { Term.record = true; defined = true; _ } ->
            Unify.convertible st level l r
        | _ -> false)
    | _ -> false
  in
  let matches side u =
    Unify.convertible st level side (Eval.force_operand st u)
  in
  (* A clause split can remove inaccessible slots from both spines.
     Require exactly the same decreasing slots below the extra binder. *)
  let rec same_slots upper left right =
    Term.tick st;
    match (left, right) with
    | [], [] -> true
    | Term.EApp a :: xs, Term.EApp b :: ys -> (
        match (Eval.force_operand st a, Eval.force_operand st b) with
        | Term.VRigid (i, []), Term.VRigid (j, [])
          when i = j && i >= 0 && i < upper ->
            same_slots i xs ys
        | _ -> false)
    | _ -> false
  in
  let extends args = function
    | Term.EApp op :: rest -> (
        match Eval.force_operand st op with
        | Term.VRigid (slot, []) when slot = level - 1 -> (
            same_slots slot args rest
            ||
            match rest with
            | Term.EApp other :: prefix when slot > 0 -> (
                match Eval.force_operand st other with
                | Term.VRigid (i, []) when i = slot - 1 ->
                    same_slots i args prefix
                | _ -> false)
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  let index_join q =
    match (Eval.force st q.Term.left, Eval.force st q.right) with
    | Term.VLevel (0, (_ :: _ :: _ as atoms)), Term.VFlex (m, args)
      when not (Term.meta_frozen st m) ->
        let flexible = ref false in
        List.for_all
          (fun (atom, offset) ->
            Term.tick st;
            offset = 0
            &&
            match Eval.force st atom with
            | Term.VFlex (id, spine) when id > m && not (Term.meta_frozen st id)
              ->
                flexible := true;
                extends args spine
            | Term.VRigid (slot, []) -> slot >= 0 && slot < level - 1
            | _ -> false)
          atoms
        && !flexible
    | _ -> false
  in
  (* A dependent pair method compares [P (fst z) (snd z)] with a
     result that mentions z. Test reconstruction of the candidate's
     own family in isolation. Leave the original queue and assignments
     untouched for commit, including the carrier universe equation. *)
  let pending =
    match st.postponed with
    | q :: rest as saved
      when rest != before
           && q.level = level + 1
           && (not q.guarded) && st.operand_capture = None
           && not (Options.cumulativity e.options || Eval.rewriting_active st)
      -> (
        match (Eval.force st q.left, Eval.force st q.right) with
        | Term.VFlex (m, Term.EApp a :: Term.EApp b :: _), Term.VDef _
          when m >= first
               &&
               match (Eval.force_operand st a, Eval.force_operand st b) with
               | ( Term.VRigid (x, [ Term.EProj (1, _) ]),
                   Term.VRigid (y, [ Term.EProj (0, _) ]) ) ->
                   x = level && y = x
               | _ -> false ->
            let fits =
              Unify.trial ~commit:false st (fun () ->
                  let isolated = [ q ] in
                  st.postponed <- isolated;
                  if
                    not
                      (Unify.try_stuck_family
                         ~projection:(Session.Ids.find_opt e.session.fields)
                         st
                      && st.postponed == isolated && Term.meta_solved st m
                      && (match st.solution_trail with
                         | Some [ (id, _) ] -> id = m
                         | _ -> false)
                      && Unify.convertible st q.level q.left q.right)
                  then raise Term.Mismatch;
                  st.postponed <- saved)
            in
            if fits = Unify.Fits then rest else saved
        | _ -> saved)
    | qs -> qs
  in
  (* Matching a specialised function domain can fix several levels
     before we compare the join. Ignore only an unguarded prefix of
     identical rigid variables, leaving the join and older queue intact. *)
  let rec skip_equal (qs : Term.postponed list) =
    if qs == before then qs
    else
      match qs with
      | q :: rest
        when rest != before && q.level = level && (not q.guarded)
             && st.operand_capture = None -> (
          Term.tick st;
          match (Eval.force st q.left, Eval.force st q.right) with
          | Term.VRigid (i, []), Term.VRigid (j, []) when i = j ->
              skip_equal rest
          | _ -> qs)
      | _ -> qs
  in
  match (skip_equal pending, result, goal) with
  | ( first :: rest,
      Term.VDef (a, [ Term.EApp i; Term.EApp x; Term.EApp u ]),
      Term.VDef (b, [ Term.EApp j; Term.EApp y; Term.EApp v ]) )
    when first.level = level && (not first.guarded) && a = b && a >= 0
         && st.operand_capture = None
         && (not (Options.cumulativity e.options || Eval.rewriting_active st))
         && matching_carriers x y -> (
      match (Term.global st a).type_ with
      | Term.Pi
          ( _,
            Term.Def l,
            Term.Pi (binder, Term.Sort (Term.Universe (Term.Var 0)), tail) )
        when l = Term.level_type && not binder.irrelevant -> (
          let carrier (q : Term.postponed) =
            matches q.left u && matches q.right v
          in
          (rest == before && carrier first)
          ||
          match tail with
          | Term.Pi (_, Term.Def l, _) when l = Term.level_type ->
              index_join first
              && Unify.convertible st level first.left (Eval.force_operand st i)
              && Unify.convertible st level first.right
                   (Eval.force_operand st j)
              && (rest == before
                 ||
                 match skip_equal rest with
                 | q :: tail
                   when tail == before && q.level = level && not q.guarded ->
                     carrier q
                 | _ -> false)
          | _ -> false)
      | _ -> false)
  | _ -> false
