let[@zero_alloc strict] rec group_member (id : int) (functions @ local) =
  match functions with
  | [] -> false
  | (other, _, _, _) :: rest -> other = id || group_member id rest

let first_member functions =
  List.fold_left (fun first (id, _, _, _) -> min first id) max_int functions

(* Readback can share an application between several branches. Keep only
   completed visits within one walk. A bounded hash prefix picks a bucket,
   and only physical identity permits skipping a second visit. *)
module Visited = struct
  let buckets = 512
  let ways = 16

  (* Probe consecutive applications so that siblings can reuse work.
     Over a mostly distinct tree, a lookup at every node costs more
     than the traversal itself. Outside each window, still walk both
     children. Only a completed physical match can skip a subtree.
     After a hit, keep probing until a whole window goes by without
     finding another shared application. *)
  let window_size = 32
  let period = 1024

  type t = {
    mutable remaining : int;
    mutable window : int;
    mutable entries : Term.term array;
    mutable cursors : int array;
  }

  let create () =
    { remaining = 65_536; window = 0; entries = [||]; cursors = [||] }

  let[@inline] visit core seen term ~hit (scan @ local) =
    if seen.remaining > 0 then (
      seen.remaining <- seen.remaining - 1;
      scan ())
    else (
      Term.tick core;
      seen.window <- seen.window + 1;
      if seen.window = window_size then (
        seen.window <- 0;
        seen.remaining <- period - window_size);
      if Array.length seen.entries = 0 then (
        seen.entries <- Array.make (buckets * ways) (Term.Var 0);
        seen.cursors <- Array.make buckets 0);
      let bucket = Hashtbl.hash term land (buckets - 1) in
      let base = ways * bucket in
      let rec visited i =
        i < ways && (seen.entries.(base + i) == term || visited (i + 1))
      in
      if visited 0 then (
        seen.remaining <- 0;
        seen.window <- 0;
        hit)
      else
        let result = scan () in
        let slot = seen.cursors.(bucket) in
        seen.entries.(base + slot) <- term;
        seen.cursors.(bucket) <- (slot + 1) land (ways - 1);
        result)
end

(* [Inspect] carries the solutions proved independent of the group
   before the first possible reference or the scan limit. *)
type reachability = Earlier | Inspect of int list

let needs_inspection = function Earlier -> false | Inspect _ -> true

type scan = Shape | Clause | Instances of int ref | Retained of int ref

let scan_limit = 1 lsl 16
let clause_limit = 1 lsl 23
let retained_scan () = Retained (ref scan_limit)

(* Whether the value can reach a definition at or after the first member,
   or an unsolved metavariable, without expanding the clause. A definition
   completed before the group's first id only mentions earlier ids, so it
   cannot unfold to a possible call; evaluation rules only add those
   definitions and the arguments they are given. Later definitions count
   as possible calls unless the caller proves they only project an
   argument. Every unsolved metavariable remains a possible call. The walk
   reads each solved metavariable once. Shape probes stop at the small
   limit. During component discovery, charge the rest of a large clause
   to the checker rather than immediately reading back every solution. *)
let raw_references ?(projection = fun _ -> false) mode (core : Term.t)
    first_member (scan @ local) =
  let remaining =
    match mode with
    | Retained left | Instances left -> left
    | Shape | Clause -> ref scan_limit
  in
  let read = ref [] and left = ref 256 in
  let seen = ref Null in
  let applications () =
    match !seen with
    | This table -> table
    | Null ->
        let table = Visited.create () in
        seen := This table;
        table
  in
  let exception Possible in
  let step () =
    decr remaining;
    if !remaining < 0 then (
      (match mode with
      | Clause -> ()
      | Instances _ when !remaining >= -clause_limit -> ()
      | _ -> raise Possible);
      (* After the initial blocks of 128 raw nodes, charge a step for
         every eight visits instead of switching to full readback.
         The application probes pay separately for each lookup. *)
      let mask = if !remaining < -clause_limit then 7 else 127 in
      if !remaining land mask = mask then Term.tick core)
  in
  let leaf () = match mode with Retained _ -> step () | _ -> () in
  let rec value = function
    | Term.VRigid (_, spine) ->
        leaf ();
        elims spine
    (* A solution can keep the variables that it was built from. *)
    | Term.VFlex (meta, spine) ->
        leaf ();
        solved meta;
        elims spine
    | Term.VDef (id, spine)
    | Term.VField_transport (id, spine)
    | Term.VBlocked (id, spine, _)
    | Term.VCall (id, spine, _)
    | Term.VPending { Term.callee = id; arguments = spine; _ } ->
        (* A local field alias can occur inside the inferred value too.
           Its arguments still belong to this scan. *)
        if id >= first_member && not (projection id) then (
          leaf ();
          raise Possible);
        step ();
        elims spine
    | Term.VCon (_, fields) ->
        step ();
        Eval.iter_values core value fields
    | Term.VLam (binder, closure) ->
        step ();
        binder_terms binder;
        closure_terms closure
    | Term.VPi (binder, domain, closure) ->
        step ();
        binder_terms binder;
        value domain;
        closure_terms closure
    | Term.VSort (Term.VUniverse v | Term.VProposition v | Term.VStrict v) ->
        leaf ();
        value v
    | Term.VLevel (_, atoms) ->
        leaf ();
        List.iter (fun (atom, _) -> value atom) atoms
    | Term.VSort
        ( Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _
        | Term.VInterval_universe | Term.VLevel_universe | Term.VSize_universe
          )
    | Term.VLit _ ->
        leaf ()
  and elims spine =
    List.iter
      (function
        | Term.EApp v ->
            let v = Eval.force_operand core v in
            value v
        | Term.EProj _ -> leaf ())
      spine
  and closure_terms { Term.env; body } =
    List.iter (fun cell -> value (Eval.force_operand core cell)) env;
    syntax body
  and binder_terms (binder : Term.binder) =
    Option.iter syntax binder.tactic;
    match binder.transport_levels with
    | Term.Open_levels (a, b) ->
        syntax a;
        syntax b
    | Term.Unknown_levels | Term.Closed_levels _ -> ()
  and solved meta =
    match core.Term.metas.(meta).Term.solution with
    | None -> raise Possible
    | Some solution ->
        if not (List.mem meta !read) then (
          if !left = 0 then raise Possible;
          (* Reserve capacity on entry, including for nested solutions.
             Only publish the id after checking its entire image. *)
          decr left;
          value solution;
          read := meta :: !read)
  and syntax term =
    step ();
    match term with
    | Term.Def id ->
        if id >= first_member && not (projection id) then raise Possible
    | Term.Meta meta -> solved meta
    | Term.Var _ | Term.Con _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        ()
    | Term.Lam (binder, body) ->
        binder_terms binder;
        syntax body
    | Term.Pi (binder, domain, body) ->
        binder_terms binder;
        syntax domain;
        syntax body
    (* No substitution takes place here. The same syntax has the same
       references in every closure, whose environment we scan separately.
       A possible member aborts the walk before the visit is published. *)
    | Term.App (fn, argument) when !remaining < 0 ->
        Visited.visit core (applications ()) term ~hit:() (fun () ->
            prefix fn;
            syntax argument)
        [@nontail]
    | Term.App (fn, argument) ->
        syntax fn;
        syntax argument
    | Term.Proj (record, _, _) -> syntax record
    | Term.Sort (Term.Universe l | Term.Proposition l | Term.Strict l) ->
        syntax l
  (* Probe the complete application once. Its left prefixes have the same
     head and compete for the same slots on long spines. Charge every
     prefix and let each argument start its own ordinary syntax walk. *)
  and prefix = function
    | Term.App (fn, arg) ->
        step ();
        prefix fn;
        syntax arg
    | head -> syntax head
  in
  match scan value syntax with
  | () -> Earlier
  | exception Possible -> Inspect !read

let may_reach_member ?(mode = Shape) ?projection core first_member env term =
  needs_inspection
    (raw_references ?projection mode core first_member (fun value syntax ->
         List.iter (fun cell -> value (Eval.force_operand core cell)) env;
         syntax term))

(* An ordinary solved argument may contain a large proof. Use the same
   bounded syntax scan as for instance solutions. Any later reference,
   flexible head or incomplete scan still requires full readback. *)
let earlier_application (core : Term.t) first_member env term =
  match term with
  | Term.App _
    when core.call_inference = Term.Unique
         && core.faces.path < 0
         && core.scope.completed_globals > 0
         && core.operand_capture = None
         && not (Eval.rewriting_active core) ->
      let boundary = min first_member core.scope.completed_globals in
      not
        (may_reach_member
           ~mode:(Instances (ref scan_limit))
           core boundary env term)
  | _ -> false

(* An inferred argument can contain an entire proof under a lambda, next
   to a single call of interest. Check each subvalue before opening it.
   A negative raw scan prunes only that subvalue. Keep flexible heads
   conservative and let the caller fall back to quotation. *)
let readback_calls ?projection ?(mode = Clause) core first_member possible size
    value =
  let query = Eval.Readback.Calls possible in
  let spent () =
    match mode with
    | Retained left -> !left <= 0
    | Instances left -> !left < -clause_limit
    | Shape | Clause -> false
  in
  let rec visit level value =
    spent ()
    || needs_inspection
         (raw_references ?projection mode core first_member (fun scan _ ->
              scan value))
       && (spent () || Eval.readback_occurs core query visit level value)
  in
  visit size value

(* The members of the group that [term] mentions, added to [found] once
   each. An instantiated clause can be far larger than the clause, and
   the walk should not allocate for every other definition it meets. *)
let mentioned_members core (functions @ local) found term =
  let seen = Visited.create () in
  let rec go found = function
    | Term.Def id ->
        if group_member id functions && not (List.mem id found) then id :: found
        else found
    | Term.Var _ | Term.Con _ | Term.Meta _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        found
    | Term.Lam (_, body)
    | Term.Proj (body, _, _)
    | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body)
      ->
        go found body
    | Term.Pi (_, domain, body) -> go (go found domain) body
    | Term.App (fn, argument) as term ->
        Visited.visit core seen term ~hit:found (fun () ->
            go (go found fn) argument)
        [@nontail]
  in
  go found term [@nontail]

(* Collect the same heads as [mentioned_members] after instantiation.
   Like [Unify.instantiate_solved], evaluate a solved application as a
   whole: a solution may discard an argument. Never inspect intermediate
   prefixes as independent calls. *)
let inspect_clause ?projection mode core first_member functions count found
    earlier term =
  let seen = ref found in
  let collect id =
    if group_member id functions && not (List.mem id !seen) then
      seen := id :: !seen
  in
  (* The first scan can stop on a later declaration in a sibling.
     An already inspected solution still cannot reach a group member
     on bare variables. Any other argument can introduce a call or
     disappear during evaluation. Inspect that application as usual. *)
  let rec variables = function
    | Term.App (fn, Term.Var _) -> variables fn
    | Term.Meta _ -> true
    | _ -> false
  in
  (* The source scan can spend its entire allowance before the first
     solved argument. Reserve one shared scan of applied values for
     the clause. A spent scan still requires exact readback. *)
  let applied =
    match mode with
    | Retained _ -> Retained (ref (4 * scan_limit))
    | Instances _ -> Instances (ref scan_limit)
    | _ -> mode
  in
  let read_instance = ref false in
  (* Retained applications can close over proofs too large for both
     short scans. Use the charged instance walk once per clause before
     materializing those proofs. A possible call or a spent walk still
     goes through the same readback as before. *)
  let dense = Instances (ref scan_limit) in
  let solution size id term =
    if earlier <> [] && variables term && List.mem id earlier then ()
    else if
      may_reach_member ~mode core first_member [] term
      &&
      (* The first application may contain the capture that spent the
         clause scan. After reading it, share one further instance scan
         across later solutions on bare variables. Any doubt still needs
         full readback. *)
      match (mode, applied) with
      | Instances left, Instances rest
        when !left < -clause_limit && !rest >= -clause_limit ->
          if !read_instance then
            (not (variables term))
            || may_reach_member ~mode:applied core first_member [] term
          else (
            read_instance := true;
            true)
      | _ -> true
    then
      let env =
        List.init size (fun i ->
            { Term.operand_raw = Term.VRigid (size - 1 - i, []) })
      in
      let value = Eval.eval core env term in
      let record id =
        collect id;
        false
      in
      let inspect mode =
        readback_calls ?projection ~mode core first_member record size value
      in
      (* If the syntax scan runs out in the middle of an applied
         value, retry that value with the same shared reserve as
         later arguments. Collection is idempotent. *)
      let unresolved =
        match mode with
        | Retained left ->
            (!left <= 0 || inspect mode)
            && (!left > 0 || inspect applied)
            && inspect dense
        | Instances left ->
            (* Once the raw scan is spent, collect calls during shared
               readback. A flexible head still needs quotation to find
               calls in its arguments. *)
            inspect mode
            && (!left >= -clause_limit
               || Eval.readback_may_call core size record value)
        | _ -> inspect mode
      in
      if unresolved then
        seen :=
          mentioned_members core functions !seen (Eval.quote core size value)
  in
  let rec visit size term =
    match Unify.application_head term with
    | Term.Meta id when Term.meta_solved core id -> solution size id term
    | _ -> arguments size term
  and arguments size = function
    | Term.App (fn, arg) ->
        arguments size fn;
        visit size arg
    | Term.Pi (_, domain, body) ->
        visit size domain;
        visit (size + 1) body
    | Term.Lam (_, body) -> visit (size + 1) body
    | Term.Proj (body, _, _)
    | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body)
      ->
        visit size body
    | Term.Def id -> collect id
    | Term.Var _ | Term.Con _ | Term.Meta _ | Term.Lit _ | Term.Sort _ -> ()
  in
  visit count term;
  !seen

(* Retained calls can capture large environments. Share the bounded probe
   across this clause, its solutions and all subvalues. Flexible heads
   and spent probes require ordinary quotation of the argument. *)
let clause_members ?projection ?(bounded = false) core first_member functions
    count found term =
  (* Ordinary instances can carry shared evidence large enough to
     exhaust a shape probe while staying cheap to inspect in raw form.
     Keep the clause walk and its charges up to the dense charging
     threshold. Beyond it, inspect the complete solved application. *)
  let mode =
    if not bounded then Clause
    else if core.Term.call_inference = Term.Unique then
      Instances (ref scan_limit)
    else retained_scan ()
  in
  match raw_references mode core first_member (fun _ syntax -> syntax term) with
  | Earlier -> found
  | Inspect earlier ->
      inspect_clause ?projection mode core first_member functions count found
        earlier term

(* Only a group reference or a metavariable can expose a recursive call.
   Scan applications from the last argument to the head, so a long chain of
   applications stays in tail position. *)
let[@zero_alloc strict] rec may_call (functions @ local) (term @ local) =
  match term with
  | Term.Def id -> group_member id functions
  | Term.Meta _ -> true
  | Term.App (fn, argument) ->
      may_call functions argument || may_call functions fn
  | Term.Pi (_, domain, body) ->
      may_call functions domain || may_call functions body
  | Term.Lam (_, body)
  | Term.Proj (body, _, _)
  | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body) ->
      may_call functions body
  | Term.Var _ | Term.Con _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      false

external make_slots : int -> Term.value -> Term.value array @ local @@ portable
  = "%makearray_dynamic"

let environment_slots core size env = exclave_
  let slots = make_slots size (Term.VDef (Term.erased, [])) in
  let rec fill (slots @ local) index = function
    | [] -> ()
    | value :: rest ->
        let value = Eval.force_operand core value in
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
        let value = Eval.force_operand core value in
        let value =
          match value with
          | Term.VRigid (level, []) ->
              Term.tick core;
              slots.(size - 1 - level)
          | _ -> Eval.eval core env (Eval.quote core size value)
        in
        { Term.operand_raw = value } :: refresh slots rest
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
    match Eval.force core type_ with
    | Term.VPi (_, _, closure) ->
        target (level + 1)
          (Eval.instantiate core closure (Term.VRigid (level, [])))
    | Term.VDef (id, _) as type_ -> (
        (* Agda's setMasks uses telViewPath on each argument type.
           A function returning a path can therefore carry a structural
           argument through a lifted local definition. *)
        match Session.path_type e type_ with
        | Some (_, family, _, _) ->
            Term.tick core;
            target (level + 1)
              (Eval.apply core family (Term.VRigid (level, [])))
        | None -> (
            (* Agda represents I as a datatype. Here a lifted line
               variable has a primitive domain. Keep its column for
               comparing a nullary point through the local call. *)
            match (Term.global core id).Term.definition with
            | Term.Datatype _ | Term.Primitive Term.Interval_type -> true
            | _ -> Option.is_some (Sizes.size_type e type_)))
    | _ -> false
  in
  (* A saturated, non-rewriting datatype is structural before and after
     evaluating its indices. Use the original identity environment for the
     remaining binders, as successive instantiations would. *)
  let rec datatype count = function
    | Term.App (fn, _) when count < 32 -> datatype (count + 1) fn
    | Term.Def id when id >= 0 -> (
        match (Term.global core id).Term.definition with
        | Term.Datatype info -> info.parameters + info.indices = count
        | _ -> false)
    | _ -> false
  in
  let plain =
    core.faces.path < 0
    && core.call_inference = Term.Unique
    && core.operand_capture = None
    && (not core.scope.reading_line)
    && (not core.scope.reading_endpoint)
    && not (Eval.rewriting_active core)
  in
  let rec telescope level type_ =
    Term.tick core;
    match Eval.force core type_ with
    | Term.VPi (_, domain, closure) ->
        target level domain :: more level closure.Term.env closure.body
    | value -> (
        match Session.path_type e value with
        | Some (_, family, _, _) ->
            (* Keep the column aligned, but never count the interval as descent. *)
            false
            :: telescope (level + 1)
                 (Eval.apply core family (Term.VRigid (level, [])))
        | None -> [])
  and more level env body =
    let x = Term.VRigid (level, []) in
    match body with
    | Term.Pi (_, domain, rest) when plain && datatype 0 domain ->
        Term.tick core;
        true :: more (level + 1) ({ Term.operand_raw = x } :: env) rest
    | _ -> telescope (level + 1) (Eval.instantiate_body core env body x)
  in
  Array.of_list (telescope 0 type_)

(* Forced constructor fields as already evaluated lazy values. *)
let[@tail_mod_cons] rec lazy_fields core = function
  | [] -> []
  | field :: more ->
      Lazy.from_val (Eval.force_operand core field) :: lazy_fields core more

(* The fields of a neutral value of an eta record, last first: a split on it
   projects. *)
let projected_fields core (info : Term.datatype) value =
  let fields = ref [] in
  Array.iteri
    (fun field projection ->
      let operand_raw = Eval.project core value field projection in
      fields := { Term.operand_raw } :: !fields)
    info.projections;
  !fields
