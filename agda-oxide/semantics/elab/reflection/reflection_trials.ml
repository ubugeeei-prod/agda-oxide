(* Discarding what a [runSpeculative] made when it asks for that: the holes
   it may leave open, and the data that may leave it. *)

module Values = Reflection_values

(* The discarded action returned the telescope of a constructor. *)
exception Telescope of Term.term

let pending (r : Tc_run.t) =
  Session.unsupported r.e r.token "runSpeculative with pending obligations"

(* The open metavariable that an obligation of this run is about. *)
let open_meta (r : Tc_run.t) (goal : Session.obligation) =
  match goal.obligation_meta with
  | Term.VFlex (id, _)
    when goal.obligation_token = r.token
         && (not goal.obligation_binder)
         && (not goal.obligation_irrelevant)
         && id >= 0
         && id < Term.meta_count r.e.core
         && not (Term.meta_solved r.e.core id) ->
      id
  | _ -> pending r

(* The fresh metas are the solved type and its consecutive, unused
   constructor parameters. *)
let discard_parameters (r : Tc_run.t) first earlier limit obligations =
  let rec check index = function
    | rest when index = first && rest == earlier -> ()
    | (goal : Session.obligation) :: rest
      when index > first
           && open_meta r goal = index
           && Tc_run.at_origin r goal.obligation_ctx ->
        Term.tick r.e.core;
        check (index - 1) rest
    | _ -> pending r
  in
  check (limit - 1) obligations;
  r.e.obligations <- earlier;
  fun meta -> meta > first && meta < limit

(* The caller may have inspected the first goal's type under its
   telescope. Only remove the two original, still open branch goals.
   All other work must settle before the trial can roll back. *)
let discard_branches (r : Tc_run.t) first earlier other split =
  let second = open_meta r split in
  let last = open_meta r other in
  if second <= first || last <> second + 1 then pending r;
  let rec remove kept = function
    | rest when rest == earlier -> pending r
    | a :: b :: rest when a == other && b == split -> List.rev_append kept rest
    | goal :: rest ->
        Term.tick r.e.core;
        remove (goal :: kept) rest
    | [] -> pending r
  in
  r.e.obligations <- remove [] r.e.obligations;
  fun meta -> meta = last || meta = second

(* The holes of the trial that can be discarded one by one: its queried goal,
   the unused [argument] of a check, unknown domains, and the indices that an
   accepted comparison identified. *)
let discard_unused (r : Tc_run.t) first earlier ~argument item =
  let e = r.e in
  let recorded meta = Session.Generated.find_opt meta !(r.local_domains) in
  let is_open meta = meta >= first && not (Term.meta_solved e.core meta) in
  let accepted () =
    match item.Term.operand_raw with
    | Term.VCon (id, []) -> Session.builtin e "TRUE" = Some id
    | _ -> false
  in
  let is_shared_index meta =
    match recorded meta with
    | Some (Tc_run.Index (start, limit, _)) ->
        start = first && Term.meta_count e.core = limit && accepted ()
    | _ -> false
  in
  (* A domain is recorded by itself, next to its universe. *)
  let is_unknown_domain meta =
    let domain = if Option.is_some (recorded meta) then meta else meta + 1 in
    match recorded domain with
    | Some (Tc_run.Domain level) -> is_open domain && is_open level
    | _ -> false
  in
  let discard meta =
    is_shared_index meta
    || is_open meta
       && (meta = fst !(r.queried)
          || (meta = first + 1 && Option.is_some argument)
          || is_unknown_domain meta)
  in
  let is_recorded_goal meta (goal : Session.obligation) =
    (match recorded meta with
    | Some (Tc_run.Index (_, _, original)) -> original == goal
    | _ -> true)
    &&
    match argument with
    | Some type_ when meta = first + 1 ->
        goal.obligation_type == type_
        && goal.obligation_token = r.token
        && Tc_run.at_origin r goal.obligation_ctx
    | _ -> true
  in
  let rec remove kept = function
    | rest when rest == earlier -> List.rev_append kept rest
    | (goal : Session.obligation) :: rest -> (
        Term.tick e.core;
        match goal.obligation_meta with
        | Term.VFlex (meta, _) when discard meta && is_recorded_goal meta goal
          ->
            remove kept rest
        | _ -> remove (goal :: kept) rest)
    | [] ->
        Session.unsupported e r.token
          "runSpeculative across a changed obligation queue"
  in
  e.obligations <- remove [] e.obligations;
  discard

(* Whether the trial's result asks to discard it, with the value returned. *)
let discarded_item (r : Tc_run.t) result =
  match Values.view r (Tc_run.returned_value result) with
  | Term.VCon (pair, [ item; flag ])
    when pair = Values.sigma_pair r
         && not (Reflection_queries.boolean r (Values.operand r flag)) ->
      Some item
  | _ -> None

(* Only a rollback can discard the exact obligations of a local inquiry. The
   answer says which metavariables may stay open. *)
let discarded_holes (r : Tc_run.t) first operation result earlier =
  let e = r.e in
  let none _ = false in
  let speculative = operation = "runSpeculative" in
  let argument =
    if speculative then Trial_holes.unused_argument r first else None
  in
  let has_holes =
    fst !(r.queried) >= first
    || (not (Session.Generated.is_empty !(r.local_domains)))
    || Option.is_some argument
  in
  if not (speculative && has_holes) then none
  else
    let inquiry = Session.Generated.find_opt first !(r.local_domains) in
    match (discarded_item r result, inquiry) with
    | Some _, Some (Tc_run.Pattern (other, split)) ->
        discard_branches r first earlier other split
    | Some item, Some (Tc_run.Telescope (original, _, limit, obligations)) ->
        (* The withheld answer must be returned unchanged. *)
        if
          item.operand_raw != original
          || limit <> Term.meta_count e.core
          || e.obligations != obligations
          || e.core.postponed <> []
        then pending r;
        discard_parameters r first earlier limit obligations
    | Some item, _ -> discard_unused r first earlier ~argument item
    | None, Some (Tc_run.Telescope _ | Tc_run.Pattern _) -> pending r
    | None, _ -> none

(* A discarded action may return ordinary data, but no captured
   environment, new metavariable or private reflection key can escape.
   Inspect raw operands conservatively, without forcing a meta through a
   solution about to be rolled back. *)
let rec require_data (r : Tc_run.t) value =
  let core = r.e.core in
  let depth = Term.depth core in
  Term.tick core;
  Term.enter core;
  (match value with
  | Term.VCon (_, fields) ->
      List.iter (fun field -> require_data r field.Term.operand_raw) fields
  | Term.VLit (Term.Metavariable _) ->
      Session.unsupported r.e r.token "a metavariable escaping runSpeculative"
  | Term.VLit _ -> ()
  | _ ->
      Session.unsupported r.e r.token
        "a non-data result escaping runSpeculative");
  Term.restore_depth core depth

(* The value of the closed record [global], if [item] is that record. *)
let reloaded_record core (ctx : Session.ctx) global item =
  match Eval.force core item with
  | Term.VCon (head, _) as value -> (
      let original = Eval.eval core [] (Term.Def global) in
      match Eval.force core original with
      | Term.VCon (other, _) when head = other ->
          let expected = Eval.quote core 0 original in
          let actual = Eval.quote core ctx.level value in
          if Term.equal_terms actual expected then Some original else None
      | _ -> None)
  | _ -> None

(* A discarded instance lookup can return the selected closed record.
   Reload the original global instead of retaining any trial closures. *)
let discarded_value (r : Tc_run.t) first ctx item =
  let core = r.e.core in
  (match Session.Generated.find_opt first !(r.local_domains) with
  | Some (Tc_run.Telescope (original, term, limit, _))
    when item == original && limit = Term.meta_count core ->
      raise (Telescope term)
  | _ -> ());
  let record =
    match !(r.queried) with
    | id, Some global when id >= first -> reloaded_record core ctx global item
    | _ -> None
  in
  match record with
  | Some original -> original
  | None ->
      require_data r item;
      item
