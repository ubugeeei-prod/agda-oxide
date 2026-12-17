(* A completed point clause may still be waiting for an argument when the
   path constructor splits. Replay that clause only at its original split,
   with the same enclosing parameters and a saturated direct call. The
   function under construction stays opaque, including inside Eval.run. *)
let point (e : Session.state) (split : Session.point_split) value =
  let st = e.core in
  let rec takes_argument = function
    | Term.Bound (_, rest) ->
        Term.tick st;
        takes_argument rest
    | Term.Bind _ -> true
    | _ -> false
  in
  let rec parameters slot = function
    | [] -> slot = -1
    | Term.EApp cell :: rest when slot >= 0 -> (
        Term.tick st;
        match Eval.force st (Eval.force_operand st cell) with
        | Term.VRigid (level, []) when level = slot ->
            parameters (slot - 1) rest
        | _ -> false)
    | _ -> false
  in
  match Eval.force st value with
  | Term.VBlocked
      ( id,
        (Term.EApp last :: (Term.EApp subject :: prefix as args) as spine),
        blocker )
    when id = split.owner_id
         && blocker = Term.undefined id
         && parameters (split.arity - 2) prefix -> (
      match Eval.force st (Eval.force_operand st subject) with
      | Term.VCon (id, fields) -> (
          let info = Session.constructor_of e id in
          if info.Term.datatype <> split.data_id then value
          else
            match split.points.(info.ordinal) with
            | Some (count, tree)
              when count = info.fields
                   && List.compare_length_with fields count = 0
                   && takes_argument tree ->
                let env =
                  Eval.rev_operands (Session.arguments_of_spine e args) []
                in
                Eval.run st split.owner_id tree
                  (Eval.push_fields fields env)
                  (split.arity + count)
                  [ Eval.force_operand st last ]
                  (Session.arguments_of_spine e spine)
            | _ -> value)
      | _ -> value)
  | _ -> value

(* In [f (pair a unit) n = plus (f a n) (f unit n)], the call at
   [unit] can select another finished point. Inspect just the immediate
   operands of the result. Never recursively chase the owner's calls. *)
let resume e (split : Session.point_split) value =
  let result = point e split value in
  if result == value then value
  else
    match Eval.force e.Session.core result with
    | Term.VBlocked (id, spine, _)
      when id >= 0 && id <> split.owner_id
           && List.for_all (function Term.EApp _ -> true | _ -> false) spine ->
        let args = Session.arguments_of_spine e spine in
        Eval.apply_global e.core id (List.map (point e split) args)
    | _ -> result

let compare (e : Session.state) owner (ctx : Context.t) target left right =
  let st = e.core in
  let typed level variable_type type_ lhs rhs =
    Unify.equate_argument st ~variable_type level type_ lhs rhs
  in
  let variable_type k = Context.slot_type ctx k in
  match e.point_split with
  | Some split
    when split.owner_id = owner && st.operand_capture = None
         && (not (Eval.rewriting_active st))
         && not (Session.Ids.mem e.session.seals owner) -> (
      match
        Unify.undo_on_error st (fun () ->
            typed ctx.level variable_type target left right)
      with
      | () -> ()
      | exception Term.Mismatch -> (
          let check level variable_type type_ lhs rhs =
            let resumed = resume e split rhs in
            if resumed == rhs then raise Term.Mismatch;
            typed level variable_type type_ lhs resumed
          in
          match Eval.force st target with
          | Term.VPi (binder, domain, closure)
            when not (binder.erased || binder.irrelevant) ->
              let fresh = Term.VRigid (ctx.level, []) in
              check (ctx.level + 1)
                (fun k -> if k = ctx.level then domain else variable_type k)
                (Eval.instantiate st closure fresh)
                (Eval.apply st left fresh)
                (Eval.apply st right fresh)
          | _ -> check ctx.level variable_type target left right))
  | _ -> typed ctx.level variable_type target left right
