(* What a value reaches, read without evaluating it. A solution shares its
   parts, so its graph can be small where its normal form is not. The walk
   also reads arguments and captures that evaluation would discard: what it
   does not report cannot occur in the normal form. *)

(* A part of the graph is too deep, or a definition has no clauses yet. *)
exception Unread

type visitor = {
  definition : int -> bool;
      (** A definition, constructor or projection. [true] reads the clauses of a
          function as well. *)
  variable : int -> unit;  (** A variable outside the value, by level. *)
  open_meta : int -> unit;  (** A metavariable without a solution. *)
  lambda : Term.binder -> unit;  (** The binder of a lambda. *)
}

let ignore_all =
  {
    definition = (fun _ -> false);
    variable = ignore;
    open_meta = ignore;
    lambda = ignore;
  }

(* The nodes read so far, by identity. Many nodes of a proof begin alike, so a
   hash of the first parts of a node only selects a bucket of [ways] nodes,
   newest first. A full bucket forgets its oldest node, which can only repeat a
   visit. A node enters after its parts: however deep the sharing is, the
   repeated part of a node is then the newest of its bucket. *)
type 'a nodes = { mutable slots : 'a or_null array; mutable count : int }

let ways = 16
let first_slots = 1024
let most_slots = 1 lsl 20
let empty () = { slots = [||]; count = 0 }

let bucket slots node =
  Hashtbl.hash_param 32 64 node land ((Array.length slots / ways) - 1) * ways

let was_read { slots; _ } node =
  Array.length slots > 0
  &&
  let first = bucket slots node in
  let rec find slot =
    slot < first + ways
    &&
    match slots.(slot) with
    | This saved -> saved == node || find (slot + 1)
    | Null -> false
  in
  find first

let insert slots node =
  let first = bucket slots node in
  Array.blit slots first slots (first + 1) (ways - 1);
  slots.(first) <- This node

let grow nodes =
  let size = Array.length nodes.slots in
  let slots = Array.make (max first_slots (4 * size)) Null in
  for slot = size - 1 downto 0 do
    match nodes.slots.(slot) with This node -> insert slots node | Null -> ()
  done;
  nodes.slots <- slots

let add nodes node =
  let size = Array.length nodes.slots in
  if size = 0 || (size < most_slots && 2 * nodes.count >= size) then grow nodes;
  insert nodes.slots node;
  nodes.count <- nodes.count + 1

(* Reading a smaller part again costs less than looking it up. *)
let least_shared = 32

type walk = {
  core : Term.t;
  visitor : visitor;
  mutable visited : int;
  values : Term.value nodes;
  terms : Term.term nodes;
  environments : Term.operand list nodes;
  functions : (int, unit) Hashtbl.t;  (** Those whose clauses were read. *)
  metas : (int, unit) Hashtbl.t;  (** Those whose solutions were read. *)
}

let step walk =
  Term.tick walk.core;
  walk.visited <- walk.visited + 1

let nested walk visit node =
  let core = walk.core in
  if Term.depth core >= core.max_depth then raise_notrace Unread;
  Term.enter core;
  visit walk node;
  Term.restore_depth core (Term.depth core - 1)

let once walk nodes visit node =
  if not (was_read nodes node) then (
    let before = walk.visited in
    nested walk visit node;
    if walk.visited - before >= least_shared then add nodes node)

let rec value walk node =
  step walk;
  match node with
  | Term.VLit _ -> ()
  | Term.VRigid (level, []) -> walk.visitor.variable level
  | _ -> once walk walk.values value_parts node

and value_parts walk = function
  | Term.VRigid (level, arguments) ->
      walk.visitor.variable level;
      spine walk arguments
  | Term.VDef (id, arguments)
  | Term.VBlocked (id, arguments, _)
  | Term.VField_transport (id, arguments)
  | Term.VCall (id, arguments, _)
  | Term.VPending { Term.callee = id; arguments; _ } ->
      definition walk id;
      spine walk arguments
  | Term.VCon (id, fields) ->
      definition walk id;
      List.iter (operand walk) fields
  | Term.VFlex (id, arguments) ->
      meta walk id;
      spine walk arguments
  | Term.VLam (bound, body) ->
      walk.visitor.lambda bound;
      binder walk bound;
      closure walk body
  | Term.VPi (bound, domain, body) ->
      binder walk bound;
      value walk domain;
      closure walk body
  | Term.VSort
      (Term.VUniverse level | Term.VProposition level | Term.VStrict level) ->
      value walk level
  | Term.VLevel (_, atoms) -> List.iter (fun (atom, _) -> value walk atom) atoms
  | Term.VSort _ | Term.VLit _ -> ()

and operand walk cell = value walk cell.Term.operand_raw

and meta walk id =
  match walk.core.metas.(id).Term.solution with
  | Some solution ->
      if not (Hashtbl.mem walk.metas id) then (
        Hashtbl.replace walk.metas id ();
        value walk solution)
  | None -> walk.visitor.open_meta id

and definition walk id =
  if walk.visitor.definition id && not (Hashtbl.mem walk.functions id) then (
    Hashtbl.replace walk.functions id ();
    match (Term.global walk.core id).definition with
    | Term.Function { tree = Some tree; _ } -> nested walk clauses tree
    | Term.Function { tree = None; _ } -> raise_notrace Unread
    | _ -> ())

and clauses walk = function
  | Term.Body body -> term walk body
  | Term.Bind rest -> clauses walk rest
  | Term.Bound (bound, rest) ->
      term walk bound;
      clauses walk rest
  | Term.Split { branches; _ } ->
      Iarray.iter
        (function Some (_, tree) -> clauses walk tree | None -> ())
        branches
  | Term.Split_literal { cases; fallback; _ } ->
      Iarray.iter (fun (_, tree) -> clauses walk tree) cases;
      clauses walk fallback
  | Term.Copattern { fields; _ } -> Iarray.iter (definition walk) fields
  | Term.Unreachable -> ()

and spine walk = function
  | [] -> ()
  | Term.EApp argument :: rest ->
      operand walk argument;
      spine walk rest
  | Term.EProj (_, projection) :: rest ->
      definition walk projection;
      spine walk rest

(* The free variables of a body are cells of its environment. *)
and closure walk { Term.env; body } =
  environment walk env;
  term walk body

and environment walk = function
  | [] -> ()
  | env ->
      step walk;
      once walk walk.environments cells env

and cells walk = function
  | [] -> ()
  | first :: rest ->
      operand walk first;
      environment walk rest

and term walk node =
  step walk;
  match node with
  | Term.Var _ | Term.Lit _ -> ()
  | Term.Def id | Term.Con id -> definition walk id
  | Term.Meta id -> meta walk id
  | _ -> once walk walk.terms term_parts node

and term_parts walk = function
  | Term.Lam (bound, body) ->
      walk.visitor.lambda bound;
      binder walk bound;
      term walk body
  | Term.Pi (bound, domain, body) ->
      binder walk bound;
      term walk domain;
      term walk body
  | Term.App (fn, argument) ->
      term walk fn;
      term walk argument
  | Term.Proj (record, _, projection) ->
      definition walk projection;
      term walk record
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      term walk level
  | Term.Sort _ | Term.Var _ | Term.Lit _ | Term.Def _ | Term.Con _
  | Term.Meta _ ->
      ()

and binder walk bound =
  Option.iter (term walk) bound.Term.tactic;
  match bound.transport_levels with
  | Term.Open_levels (domain, codomain) ->
      term walk domain;
      term walk codomain
  | Term.Unknown_levels | Term.Closed_levels _ -> ()

let start core visitor =
  {
    core;
    visitor;
    visited = 0;
    values = empty ();
    terms = empty ();
    environments = empty ();
    functions = Hashtbl.create 1;
    metas = Hashtbl.create 1;
  }

(* Read one more value, except for the parts that [walk] read before. The
   visitor can end this by an exception. Solutions and functions are marked
   before their parts, so the walk then forgets them. *)
let read walk node =
  let depth = Term.depth walk.core in
  match value walk node with
  | () -> ()
  | exception error ->
      Term.restore_depth walk.core depth;
      Hashtbl.reset walk.metas;
      Hashtbl.reset walk.functions;
      raise error

let iter core visitor node = read (start core visitor) node
let search_steps = 65_536

exception Found

(* Whether evaluating [node] can still meet an open metavariable other than the
   [known] ones. Also read the functions of the current group: evaluation can
   unfold them, and the bodies of completed ones hold no metavariable. An
   unfinished search says yes. *)
let may_hold_meta ?(known = fun _ -> false) core node =
  let completed = core.Term.scope.completed_globals in
  let search () =
    match
      iter core
        {
          ignore_all with
          open_meta = (fun id -> if not (known id) then raise_notrace Found);
          definition = (fun id -> id >= completed);
        }
        node
    with
    | () -> false
    | exception (Found | Unread) -> true
  in
  Term.attempt core ~steps:search_steps search |> Option.value ~default:true
