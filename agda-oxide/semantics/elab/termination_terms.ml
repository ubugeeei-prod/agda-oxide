let[@zero_alloc strict] rec group_member (id : int) (functions @ local) =
  match functions with
  | [] -> false
  | (other, _, _, _) :: rest -> other = id || group_member id rest

(* Readback can share an application between several branches. Keep only
   completed visits within one walk. A bounded hash prefix picks a bucket,
   and only physical identity permits skipping a second visit. *)
module Visited = struct
  let buckets = 512
  let ways = 16

  (* Probe consecutive applications so that siblings can reuse work.
     Over a mostly distinct tree, a lookup at every node costs more
     than the traversal itself. Outside each window, still walk both
     children. Only a completed physical match can skip a subtree. *)
  let window_size = 32
  let period = 1024

  type t = {
    mutable remaining : int;
    mutable window : int;
    mutable entries : Core.term array;
    mutable cursors : int array;
  }

  let create () =
    { remaining = 65_536; window = 0; entries = [||]; cursors = [||] }

  let[@inline] visit core seen term ~hit (scan @ local) =
    if seen.remaining > 0 then (
      seen.remaining <- seen.remaining - 1;
      scan ())
    else (
      Core.tick core;
      seen.window <- seen.window + 1;
      if seen.window = window_size then (
        seen.window <- 0;
        seen.remaining <- period - window_size);
      if Array.length seen.entries = 0 then (
        seen.entries <- Array.make (buckets * ways) (Core.Var 0);
        seen.cursors <- Array.make buckets 0);
      let bucket = Hashtbl.hash term land (buckets - 1) in
      let base = ways * bucket in
      let rec visited i =
        i < ways && (seen.entries.(base + i) == term || visited (i + 1))
      in
      if visited 0 then hit
      else
        let result = scan () in
        let slot = seen.cursors.(bucket) in
        seen.entries.(base + slot) <- term;
        seen.cursors.(bucket) <- (slot + 1) land (ways - 1);
        result)
end

(* The members of the group that [term] mentions, added to [found] once
   each. An instantiated clause can be far larger than the clause, and
   the walk should not allocate for every other definition it meets. *)
let mentioned_members core (functions @ local) found term =
  let seen = Visited.create () in
  let rec go found = function
    | Core.Def id ->
        if group_member id functions && not (List.mem id found) then id :: found
        else found
    | Core.Var _ | Core.Con _ | Core.Meta _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        found
    | Core.Lam (_, body)
    | Core.Proj (body, _, _)
    | Core.Sort (Core.Universe body | Core.Proposition body | Core.Strict body)
      ->
        go found body
    | Core.Pi (_, domain, body) -> go (go found domain) body
    | Core.App (fn, argument) as term ->
        Visited.visit core seen term ~hit:found (fun () ->
            go (go found fn) argument)
        [@nontail]
  in
  go found term [@nontail]

(* Only a group reference or a metavariable can expose a recursive call.
   Scan applications from the last argument to the head, so a long chain of
   applications stays in tail position. *)
let[@zero_alloc strict] rec may_call (functions @ local) (term @ local) =
  match term with
  | Core.Def id -> group_member id functions
  | Core.Meta _ -> true
  | Core.App (fn, argument) ->
      may_call functions argument || may_call functions fn
  | Core.Pi (_, domain, body) ->
      may_call functions domain || may_call functions body
  | Core.Lam (_, body)
  | Core.Proj (body, _, _)
  | Core.Sort (Core.Universe body | Core.Proposition body | Core.Strict body) ->
      may_call functions body
  | Core.Var _ | Core.Con _ | Core.Lit _
  | Core.Sort
      ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
      | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
      false

external make_slots : int -> Core.value -> Core.value array @ local @@ portable
  = "%makearray_dynamic"

let environment_slots core size env = exclave_
  let slots = make_slots size (Core.VDef (Core.erased, [])) in
  let rec fill (slots @ local) index = function
    | [] -> ()
    | value :: rest ->
        let value = Core.force_operand core value in
        slots.(index) <- value;
        fill slots (index + 1) rest
  in
  fill slots 0 env;
  slots

let refresh_environment core size env =
  let slots = environment_slots core size env in
  let[@tail_mod_cons] rec refresh (slots @ local) = function
    | [] -> []
    | value :: rest ->
        let value = Core.force_operand core value in
        let value =
          match value with
          | Core.VRigid (level, []) ->
              Core.tick core;
              slots.(size - 1 - level)
          | _ -> Core.eval core env (Core.quote core size value)
        in
        { Core.operand_raw = value } :: refresh slots rest
  in
  refresh slots env [@nontail]

(* Without K, a parameter counts for structural descent only when its type,
   under its own arguments, is a datatype or a record type (Agda's [setMasks],
   issue #1023). Matching at another type can make a value smaller only
   through an equation such as [WOne ≡ X], which K would be needed to trust.
   A parameter after the declared telescope, such as one bound by a lambda
   in the body, is never structural. *)
let structural_parameters e type_ =
  let core = e.Session.core in
  let rec target level type_ =
    match Core.force core type_ with
    | Core.VPi (_, _, closure) ->
        target (level + 1)
          (Core.instantiate core closure (Core.VRigid (level, [])))
    | Core.VDef (id, _) as type_ -> (
        (* Agda's setMasks uses telViewPath on each argument type.
           A function returning a path can therefore carry a structural
           argument through a lifted local definition. *)
        match Session.path_type e type_ with
        | Some (_, family, _, _) ->
            Core.tick core;
            target (level + 1)
              (Core.apply core family (Core.VRigid (level, [])))
        | None ->
            Session.datatype_of e id <> None
            || Option.is_some (Sizes.size_type e type_))
    | _ -> false
  in
  let rec telescope level type_ =
    Core.tick core;
    match Core.force core type_ with
    | Core.VPi (_, domain, closure) ->
        target level domain
        :: telescope (level + 1)
             (Core.instantiate core closure (Core.VRigid (level, [])))
    | value -> (
        match Session.path_type e value with
        | Some (_, family, _, _) ->
            (* Keep the column aligned, but never count the interval as descent. *)
            false
            :: telescope (level + 1)
                 (Core.apply core family (Core.VRigid (level, [])))
        | None -> [])
  in
  Array.of_list (telescope 0 type_)

(* Forced constructor fields as already evaluated lazy values. *)
let[@tail_mod_cons] rec lazy_fields core = function
  | [] -> []
  | field :: more ->
      Lazy.from_val (Core.force_operand core field) :: lazy_fields core more
