(* Read a solution without evaluating it. Like Agda's [usableMod], judge a call
   by its name: the body of a run-time definition passed its own check. When no
   erased name or variable occurs anywhere, every position is usable. *)

exception Undecided

type 'a table = 'a or_null array ref

let slots = 8192
let width = 16

(* Small solutions need no table. *)
let first_shared = 256

type walk = {
  e : Session.state;
  ctx : Context.t;
  mutable visited : int;
  values : Term.value table;
  terms : Term.term table;
  environments : Term.operand list table;
}

(* Whether the walk has read this very node. Forgetting one only repeats its
   visit. *)
let seen walk (table : 'a table) (node : 'a) =
  let visit () =
    if Array.length !table = 0 then table := Array.make slots Null;
    let first =
      Hashtbl.hash_param 32 32 node land ((slots / width) - 1) * width
    in
    let rec find slot =
      slot < first + width
      &&
      match !table.(slot) with
      | This saved -> saved == node || find (slot + 1)
      | Null -> false
    in
    find first
    ||
    (Array.blit !table first !table (first + 1) (width - 1);
     !table.(first) <- This node;
     false)
  in
  walk.visited >= first_shared && visit ()

let step walk =
  Term.tick walk.e.Session.core;
  walk.visited <- walk.visited + 1

(* The checker that follows reports a solution that is too deep. *)
let enter walk =
  let core = walk.e.Session.core in
  if Term.depth core >= core.max_depth then raise_notrace Undecided;
  Term.enter core

let leave walk =
  let core = walk.e.Session.core in
  Term.restore_depth core (Term.depth core - 1)

let name walk id =
  if id <> Term.erased && (id < 0 || Session.Ids.mem walk.e.session.erased id)
  then raise_notrace Undecided

let binder (binder : Term.binder) =
  if binder.erased then raise_notrace Undecided

let variable walk level =
  if
    level >= walk.ctx.Context.level
    || (level >= 0 && (Context.slot_binder walk.ctx level).Term.erased)
  then raise_notrace Undecided

let rec value walk node =
  step walk;
  match node with
  | Term.VLit _ -> ()
  | Term.VRigid (level, []) -> variable walk level
  | _ when seen walk walk.values node -> ()
  | _ ->
      enter walk;
      parts walk node;
      leave walk

and parts walk = function
  | Term.VRigid (level, arguments) ->
      variable walk level;
      spine walk arguments
  | Term.VDef (id, arguments)
  | Term.VBlocked (id, arguments, _)
  | Term.VCall (id, arguments, _)
  | Term.VPending { Term.callee = id; arguments; _ } ->
      name walk id;
      spine walk arguments
  | Term.VCon (id, fields) ->
      name walk id;
      List.iter (cell walk) fields
  | Term.VFlex (meta, arguments) ->
      solution walk meta;
      spine walk arguments
  | Term.VLam (bound, body) ->
      binder bound;
      closure walk body
  | Term.VPi (_, domain, body) ->
      (* The domain of an erased input may be erased. Reading it as well can
         only leave more to the full check. *)
      value walk domain;
      closure walk body
  | Term.VSort
      (Term.VUniverse level | Term.VProposition level | Term.VStrict level) ->
      value walk level
  | Term.VLevel (_, atoms) -> List.iter (fun (atom, _) -> value walk atom) atoms
  | Term.VSort _ | Term.VLit _ -> ()
  | Term.VField_transport _ -> raise_notrace Undecided

and cell walk operand = value walk operand.Term.operand_raw

and solution walk meta =
  let core = walk.e.core in
  match core.metas.(meta).Term.solution with
  | Some solution -> value walk solution
  | None -> if not (Term.meta_frozen core meta) then raise_notrace Undecided

and spine walk = function
  | [] -> ()
  | Term.EApp argument :: rest ->
      cell walk argument;
      spine walk rest
  | Term.EProj (_, projection) :: rest ->
      name walk projection;
      spine walk rest

(* The free variables of a body are cells of its environment. The body may not
   use all of them. *)
and closure walk { Term.env; body } =
  environment walk env;
  term walk body

and environment walk = function
  | [] -> ()
  | env when seen walk walk.environments env -> ()
  | first :: rest ->
      step walk;
      cell walk first;
      environment walk rest

and term walk node =
  step walk;
  match node with
  | Term.Var _ | Term.Lit _ -> ()
  | Term.Def id | Term.Con id -> name walk id
  | Term.Meta meta -> solution walk meta
  | _ when seen walk walk.terms node -> ()
  | _ ->
      enter walk;
      subterms walk node;
      leave walk

and subterms walk = function
  | Term.Lam (bound, body) ->
      binder bound;
      term walk body
  | Term.Pi (_, domain, body) ->
      term walk domain;
      term walk body
  | Term.App (fn, argument) ->
      term walk fn;
      term walk argument
  | Term.Proj (record, _, projection) ->
      name walk projection;
      term walk record
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      term walk level
  | Term.Sort _ | Term.Var _ | Term.Lit _ | Term.Def _ | Term.Con _
  | Term.Meta _ ->
      ()

let all_runtime (e : Session.state) ctx solution =
  let depth = Term.depth e.core in
  let walk =
    {
      e;
      ctx;
      visited = 0;
      values = ref [||];
      terms = ref [||];
      environments = ref [||];
    }
  in
  Fun.protect
    ~finally:(fun () -> Term.restore_depth e.core depth)
    (fun () ->
      match value walk solution with () -> true | exception Undecided -> false)
