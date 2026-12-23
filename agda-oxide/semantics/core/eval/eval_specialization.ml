module Interval = Eval_interval
module Limits = Eval_limits
module Operands = Eval_operands

(* A bounded walk that replaces the variable [size] by [point]. The cache is
   built only once a walk outgrows its first steps. *)
type walk = {
  engine : Operands.engine;
  st : Term.t;
  size : int;
  point : Term.value;
  limit : int;
  mutable fuel : int;
  cache : (Term.value * Term.value) option array Lazy.t;
}

exception Unsupported

(* The closure slots a specialized body can read. Checked levels are read
   outside the binder, so keep every slot when they are open. *)
let live_slots (p : Term.binder) (c : Term.closure) =
  match (p.tactic, p.transport_levels) with
  | None, (Term.Unknown_levels | Term.Closed_levels _) ->
      Limits.closure_slots c.body
  | _ -> -1

(* Run a call again on its specialized spine, newest argument last. *)
let replay_call (engine : Operands.engine) st id spine =
  let rec eliminate f = function
    | [] -> f
    | Term.EApp x :: xs ->
        eliminate (engine.apply st f (Operands.force_operand st x)) xs
    | Term.EProj (i, p) :: xs -> eliminate (engine.project st f i p) xs
  in
  let rec start acc = function
    | Term.EApp x :: xs -> start (Operands.force_operand st x :: acc) xs
    | rest -> eliminate (engine.apply_global st id (List.rev acc)) rest
  in
  Term.enter st;
  let result = start [] spine in
  st.Term.depth <- st.depth - 1;
  result

let rec specialize_value w depth value =
  if depth > 128 || w.fuel = 0 then raise Unsupported;
  w.fuel <- w.fuel - 1;
  Term.tick w.st;
  match value with
  | Term.VRigid (k, []) when k = w.size -> w.point
  | Term.VRigid (_, [])
  | Term.VLit _
  | Term.VLevel (_, [])
  | Term.VCon (_, [])
  | Term.VDef (_, []) ->
      value
  | _ when w.fuel > w.limit - 64 -> specialize_parts w (depth + 1) value
  | _ -> (
      let table = Lazy.force w.cache in
      let slot = Hashtbl.hash value land 2047 in
      match table.(slot) with
      | Some (v, result) when v == value -> result
      | _ ->
          let result = specialize_parts w (depth + 1) value in
          table.(slot) <- Some (value, result);
          result)

(* Return [value] itself when none of its parts changes. *)
and specialize_parts w depth value =
  let changed = ref false in
  match value with
  | Term.VLam (p, c) ->
      let env = specialize_cells w depth changed (live_slots p c) 512 c.env in
      if !changed then Term.VLam (p, { c with env }) else value
  | Term.VPi (p, domain, c) ->
      let input = specialize_value w depth domain in
      let env = specialize_cells w depth changed (live_slots p c) 512 c.env in
      if !changed || input != domain then Term.VPi (p, input, { c with env })
      else value
  | Term.VCon (id, fields) ->
      let fields = specialize_cells w depth changed (-1) 64 fields in
      if !changed then Term.VCon (id, fields) else value
  | Term.VDef (id, args)
  | Term.VBlocked (id, args, _)
  | Term.VCall (id, args, _)
    when id >= 0 ->
      let args = specialize_spine w depth changed 64 [] args in
      if !changed then replay_call w.engine w.st id args else value
  | _ when Limits.component_fits w.engine w.st w.size value -> value
  | _ -> raise Unsupported

and specialize_cell w depth changed cell =
  let value = Operands.force_operand w.st cell in
  let result = specialize_value w depth value in
  if result == value then cell
  else (
    changed := true;
    { Term.operand_raw = result })

(* Visit the cells selected by [mask], at most the first [limit]. *)
and specialize_cells w depth changed mask limit cells =
  match cells with
  | [] -> []
  | _ when mask = 0 -> cells
  | x :: rest when limit > 0 ->
      let x =
        if mask land 1 = 0 then x else specialize_cell w depth changed x
      in
      x :: specialize_cells w depth changed (mask asr 1) (limit - 1) rest
  | _ -> raise Unsupported

(* Visit a spine newest first and return it oldest first. *)
and specialize_spine w depth changed limit acc = function
  | [] -> acc
  | Term.EApp x :: xs when limit > 0 ->
      let x = specialize_cell w depth changed x in
      specialize_spine w depth changed (limit - 1) (Term.EApp x :: acc) xs
  | Term.EProj (i, p) :: xs when limit > 0 ->
      specialize_spine w depth changed (limit - 1) (Term.EProj (i, p) :: acc) xs
  | _ -> raise Unsupported

(* Specialize only the environment of a universe side. A side may
   capture previous fillers which unfold into large terms when read
   back under fresh binders. Preserve its code and specialize calls
   only if one of their arguments actually changes. *)
let specialize ?(limit = 32768) (engine : Operands.engine) st size point system
    =
  let cache = lazy (Array.make 2048 None) in
  let w = { engine; st; size; point; limit; fuel = limit; cache } in
  try Some (specialize_value w 0 system) with Unsupported -> None

(* Whether the wall reads [expected] once the face variable [slot] is at
   [endpoint]. Keep the composition coordinate fresh. *)
let literal_at_endpoint (engine : Operands.engine) st size sides expected slot
    endpoint =
  if slot < 0 || slot >= size || endpoint < 0 then false
  else
    match
      specialize ~limit:256 engine st slot (Term.VDef (endpoint, [])) sides
    with
    | None -> false
    | Some value -> (
        let partial = engine.apply st value (Term.VRigid (size, [])) in
        match
          engine.force st (engine.apply st partial (Term.VRigid (size + 1, [])))
        with
        | Term.VLit number -> Term.equal_literals expected number
        | _ -> false)

(* A wall may expose its numeral only on its face, for example when
   glueU becomes the partial element there. Restrict each literal of a
   small join independently. *)
let literal_walls (engine : Operands.engine) st size face sides literal =
  match literal with
  | Some expected when size > 0 && size < 256 ->
      let endpoints = st.Term.faces.endpoints in
      let literal_at = literal_at_endpoint engine st size sides expected in
      let rec visit depth v =
        Term.tick st;
        match engine.force st v with
        | Term.VRigid (slot, []) -> literal_at slot endpoints.one
        | v -> (
            match Interval.interval_view st v with
            | Interval.Interval_complement (Term.VRigid (slot, [])) ->
                literal_at slot endpoints.zero
            | Interval.Interval_join (a, b) when depth > 0 ->
                visit (depth - 1) a && visit (depth - 1) b
            (* Constancy on one entire face suffices on its intersection. *)
            | Interval.Interval_meet (a, b) when depth > 0 ->
                visit (depth - 1) a || visit (depth - 1) b
            | _ -> false)
      in
      visit 3 face
  | _ -> false
