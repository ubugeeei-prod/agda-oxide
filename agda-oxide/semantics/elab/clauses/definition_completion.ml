(* Whether [id] is the last definition of its group, with nothing deferred, so
   that its clauses close the group. *)
let closes_group (e : Session.state) id =
  match e.pending with
  | [ (owner, _) ] ->
      owner = id && e.deferred = [] && not (Session.Ids.mem e.session.seals id)
  | _ -> false

(* Whether the clauses split on a higher constructor. The coordinate may live
   in a record field. Its first face can wait for a split on the next field. *)
let rec splits_higher (e : Session.state) = function
  | Term.Bind rest | Term.Bound (_, rest) -> splits_higher e rest
  | Term.Split { data; branches; _ } ->
      Session.Ids.mem e.session.higher_inductive data
      || Iarray.exists
           (function
             | Some (_, branch) ->
                 Term.tick e.core;
                 splits_higher e branch
             | None -> false)
           branches
  | _ -> false

(* In a mixed copattern branch, the proof of a field may
   mention an earlier field through the owner's applied name.
   Keep the same final conversion check after termination. *)
let is_mixed_branch (e : Session.state) (node : Session.node) =
  match node.body with
  | Some { form = Parse.Ext_lambda (_, { patterns; _ } :: _); _ } ->
      (* Mixed branches move trailing arguments of the receiver
         before the projection in the field clause. *)
      List.exists
        (fun (pattern : Parse.expr) ->
          Term.tick e.core;
          match pattern.form with Parse.Dot _ -> true | _ -> false)
        patterns
  | _ -> false

(* Whether constraints of the declaration wait until its own clauses compute.
   At a nested point such as node (node x), the outer clause can
   run during splitting. The inner call still waits for this tree.
   Only the final transparent definition can close its group here. *)
let waits_for_termination (e : Session.state) id nodes tree =
  closes_group e id
  && Term.postponed e.core <> []
  && e.nesting = 0
  && (splits_higher e tree || List.exists (is_mixed_branch e) nodes)

(* [?m (fst (go k)) = n] can prune its argument when [go] splits
   on [k], but it can also reduce to a constructor. Keep the equation
   until the missing clauses decide, without assuming neutrality. The call is
   to [id] itself when [own], and to another definition otherwise. *)
let has_pending_argument (e : Session.state) id ~own value =
  let is_pending = function
    | Term.EApp operand -> (
        Term.tick e.core;
        match Eval.force e.core (Eval.force_operand e.core operand) with
        | Term.VBlocked (head, Term.EProj _ :: _, blocker) ->
            head >= 0
            && Bool.equal own (head = id)
            && blocker = Term.undefined head
            && Session.is_pending e head
        | _ -> false)
    | _ -> false
  in
  match value with
  | Term.VFlex (_, spine) -> List.exists is_pending spine
  | _ -> false

let is_blocked e id ~own (eq : Term.postponed) =
  (not eq.guarded)
  && (has_pending_argument e id ~own eq.left
     || has_pending_argument e id ~own eq.right)

(* The last transparent owner can supply its own pending telescope
   or projected call. Retry the declaration's full range at group closure,
   before termination inspects the instantiated clauses. *)
let waits_for_body (e : Session.state) id =
  closes_group e id
  && List.exists
       (fun (eq : Term.postponed) ->
         Term.tick e.core;
         match (eq.left, eq.right) with
         | Term.VBlocked (head, _, blocker), Term.VPi _ ->
             head = id
             && blocker = Term.undefined id
             && (not eq.guarded)
             && Options.cubical e.options = `None
         | _ -> is_blocked e id ~own:true eq)
       (Term.postponed e.core)

(* Whether another definition of the open block can still settle a constraint
   of this one. *)
let waits_for_block (e : Session.state) id =
  Definition_ranges.mutual_block_open e [ id ]
  && (Metas.pending_motive e id
     || List.exists
          (fun eq ->
            Term.tick e.core;
            is_blocked e id ~own:false eq)
          (Term.postponed e.core))

(* Whether the metavariables since [mark] stay open until the group closes. *)
let defers_metas (e : Session.state) ctx id token mark tree =
  let waits_for_split () =
    e.constructor_obligations <> []
    &&
    match Definition_ranges.split_argument e ctx.Context.level tree with
    | Some split -> Metas.pending_motive ~split e id
    | None -> false
  in
  e.nesting = 0
  && Option.is_none e.cumulative_mutual
  && (Definition_ranges.inferred_mutual_body e id token mark
     || Term.postponed e.core <> []
        && (waits_for_body e id || waits_for_split () || waits_for_block e id))

(* Check the constraints that waited for the clauses. Termination and
   positivity must succeed before using them. All holes are already accounted
   for. Do not solve any by unfolding. *)
let rec discharge (e : Session.state) =
  match Term.postponed e.core with
  | [] -> ()
  | eq :: rest ->
      Term.tick e.core;
      if
        (not (Metas.waits_on_goal e eq))
        && not (Unify.convertible e.core eq.Term.level eq.left eq.right)
      then Session.fail e eq.origin "unsolved constraint";
      e.core.postponed <- rest;
      discharge e
