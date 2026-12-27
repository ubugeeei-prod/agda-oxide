(* A constructor carrying a whole proof can exceed the local readback
   limit even when all of its fields are closed. Inspect the syntax and
   captures of each lambda without substituting the same closed argument at
   every use. Visit local definitions and solved metas once. Any uncertainty
   retains the obligation for ordinary settlement. *)

exception Unknown

let unknown () = raise_notrace Unknown

(* One inspection of a value against the fixed store. Definitions before
   [first_global] and metas before [first_meta] belong to completed groups. *)
type walk = {
  core : Term.t;
  pending : int -> bool;
  observed : bool;
  first_global : int;
  first_meta : int;
  globals : int;
  (* The state of each of the [globals] local definitions, then of each
     local meta. *)
  visits : Bytes.t;
  mutable budget : int;
}

let spend walk depth =
  if depth > 256 || walk.budget = 0 then unknown ();
  walk.budget <- walk.budget - 1;
  if walk.budget land 63 = 0 then Term.tick walk.core

(* Publish a visit only on return. A cycle still in progress gives no
   witness. *)
let once walk slot visit =
  match Bytes.get walk.visits slot with
  | 'x' -> ()
  | '.' -> unknown ()
  | _ ->
      Bytes.set walk.visits slot '.';
      visit ();
      Bytes.set walk.visits slot 'x'

let rec global walk depth id =
  spend walk depth;
  if id >= Term.global_count walk.core then unknown ();
  if id < 0 then (if id <> Term.erased then unknown ())
  else if id >= walk.first_global then
    once walk (id - walk.first_global) (fun () -> definition walk depth id)

(* Include the body of every local definition. *)
and definition walk depth id =
  let global = Term.global walk.core id in
  if global.sealed then unknown ();
  match global.definition with
  | Term.Datatype _ | Term.Constructor _ -> ()
  | Term.Function { tree = Some tree; constant; builtin = None } ->
      Option.iter (value walk (depth + 1)) constant;
      clause walk (depth + 1) 0 tree
  | _ -> unknown ()

and meta walk depth id =
  let core = walk.core in
  if id < 0 || id >= Term.meta_count core then unknown ();
  if id >= walk.first_meta then
    once walk
      (walk.globals + id - walk.first_meta)
      (fun () ->
        match core.metas.(id).solution with
        | Some solution -> value walk (depth + 1) solution
        | None ->
            if walk.pending id || not (walk.observed || Term.meta_frozen core id)
            then unknown ())

(* Only straight-line clauses. [slots] counts the variables in scope. *)
and clause walk depth slots tree =
  spend walk depth;
  match tree with
  | Term.Body body -> term walk (depth + 1) slots body
  | Term.Bind rest -> clause walk depth (slots + 1) rest
  | Term.Bound (bound, rest) ->
      term walk (depth + 1) slots bound;
      clause walk depth (slots + 1) rest
  | _ -> unknown ()

and term walk depth slots syntax =
  spend walk depth;
  let inner = depth + 1 in
  match syntax with
  | Term.Var index -> if index < 0 || index >= slots then unknown ()
  | Term.Lit _ -> ()
  | Term.Con id | Term.Def id -> global walk inner id
  | Term.Meta id -> meta walk inner id
  | Term.Proj (record, _, projection) ->
      term walk inner slots record;
      global walk inner projection
  | Term.Lam (_, body) -> term walk depth (slots + 1) body
  | Term.App (fn, argument) ->
      term walk inner slots argument;
      term walk depth slots fn
  | Term.Pi (_, domain, codomain) ->
      term walk inner slots domain;
      term walk depth (slots + 1) codomain
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      term walk inner slots level
  | Term.Sort _ -> ()

and value walk depth inspected =
  spend walk depth;
  let inner = depth + 1 in
  match inspected with
  | Term.VLam (_, body) -> closure walk inner body
  | Term.VCon (_, fields) -> List.iter (operand walk inner) fields
  | Term.VRigid (_, spine) -> arguments walk inner spine
  | Term.VFlex (id, spine) ->
      meta walk inner id;
      arguments walk inner spine
  | Term.VDef (id, spine) -> call walk inner id spine
  | Term.VLit _ | Term.VLevel (_, []) -> ()
  (* Force follows the reduct. For a suspended call, check its
     argument spine only when the body has already been settled. *)
  | Term.VCall (id, spine, Term.VPending suspended)
    when id = suspended.callee
         && suspended.arguments == spine
         && id >= 0 && id < walk.first_global ->
      arguments walk inner spine
  | Term.VCall (id, spine, _) when walk.observed -> call walk inner id spine
  | Term.VBlocked (id, spine, blocker)
    when walk.observed && settled_blocker walk blocker ->
      call walk inner id spine
  | Term.VCall (_, _, result) -> value walk inner result
  | Term.VLevel (_, atoms) ->
      List.iter (fun (atom, _) -> value walk inner atom) atoms
  | Term.VSort
      (Term.VUniverse level | Term.VStrict level | Term.VProposition level) ->
      value walk inner level
  | Term.VSort _ -> ()
  | Term.VPi (_, domain, codomain) ->
      value walk inner domain;
      closure walk inner codomain
  | Term.VBlocked _ | Term.VPending _ | Term.VField_transport _ -> unknown ()

and settled_blocker walk blocker =
  blocker = Term.rigid
  || Term.is_undefined blocker
     && Term.undefined_function blocker < walk.first_global

and call walk depth id spine =
  global walk depth id;
  arguments walk depth spine

and arguments walk depth spine =
  List.iter
    (function
      | Term.EApp argument -> operand walk depth argument
      | Term.EProj (_, projection) -> global walk depth projection)
    spine

and operand walk depth cell = value walk depth cell.Term.operand_raw

and closure walk depth (captured : Term.closure) =
  let slots =
    List.fold_left
      (fun slots cell ->
        operand walk depth cell;
        slots + 1)
      0 captured.env
  in
  term walk depth (slots + 1) captured.body

(* Extend the settled prefix up to [limit] and return where it ends.
   Repeated checks continue there instead of rescanning every older meta. *)
let settle (core : Term.t) limit =
  let scope = core.scope in
  let rec extend i =
    if i >= limit then i
    else (
      if i land 63 = 0 then Term.tick core;
      match core.metas.(i) with
      | { solution = None; frozen = true; _ } ->
          scope.settled_open <- i :: scope.settled_open;
          scope.settled_metas <- i + 1;
          extend (i + 1)
      | { solution = Some _; frozen = false; _ } ->
          scope.settled_metas <- i + 1;
          extend (i + 1)
      | _ -> i)
  in
  extend scope.settled_metas

(* At group completion all older metas were solved or frozen. A
   parameter is stable only while both frozen and kept. Reject a
   subsequent assignment to such a parameter even if it looks solved. *)
let stable_prefix (core : Term.t) pending limit =
  let scope = core.scope in
  let still_open i =
    match core.metas.(i) with
    | { solution = None; frozen = true; _ } -> not (pending i)
    | _ -> false
  in
  settle core limit >= limit
  && List.for_all (fun i -> i >= limit || still_open i) scope.settled_open

let max_metas = 1 lsl 20
let max_local = 16384

(* A completed prefix can include frozen, kept parameters. Recheck
   their status and scan every newer slot on each inquiry, since an
   application can still introduce or retract local solutions. *)
let settled_store (core : Term.t) pending =
  let first = core.scope.completed_metas and count = Term.meta_count core in
  let rec local_slots i =
    if i < first then true
    else (
      Term.tick core;
      Term.meta_solved core i && local_slots (i - 1))
  in
  first >= 0 && first <= max_metas && first <= count
  && count - first <= max_local
  && local_slots (count - 1)
  && stable_prefix core pending first

(* For instance search, [pending] selects dependencies not yet
   observed. A call can be bounded by its arguments and checked
   definition. *)
let closed ?(observed = false) ?(wide_record = false) (core : Term.t) pending
    solution =
  let first_global = core.scope.completed_globals
  and first_meta = core.scope.completed_metas in
  let globals = Term.global_count core - first_global
  and metas = Term.meta_count core - first_meta in
  first_global >= 0 && first_meta >= 0 && first_meta <= max_metas
  && globals >= 0 && globals <= max_local && metas >= 0 && metas <= max_local
  && stable_prefix core pending first_meta
  &&
  (* A record can repeat a large proof under several lambdas. At one
     tick per 64 visits, reserve at most an eighth of the remaining
     fuel for the longer scan. Keep the ordinary cutoff near exhaustion. *)
  let budget =
    if observed then 1 lsl 22
    else if wide_record && core.fuel >= 1 lsl 22 then 1 lsl 25
    else 1 lsl 21
  in
  let walk =
    {
      core;
      pending;
      observed;
      first_global;
      first_meta;
      globals;
      visits = Bytes.make (globals + metas) ' ';
      budget;
    }
  in
  match value walk 0 solution with () -> true | exception Unknown -> false
