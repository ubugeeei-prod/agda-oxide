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
