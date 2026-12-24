(* Each index can enter the frontier once. The heap capacity is therefore
   the number of variables, and its operations need no additional storage. *)
let[@zero_alloc] rec heap_push (heap @ local) slot (index : int) =
  let parent = (slot - 1) / 2 in
  if slot > 0 && heap.(parent) < index then (
    heap.(slot) <- heap.(parent);
    heap_push heap parent index)
  else heap.(slot) <- index

let[@zero_alloc] rec heap_sink (heap @ local) size (last : int) slot =
  let left = (2 * slot) + 1 in
  if left >= size then heap.(slot) <- last
  else
    let right = left + 1 in
    let child =
      if right < size && heap.(right) > heap.(left) then right else left
    in
    if heap.(child) <= last then heap.(slot) <- last
    else (
      heap.(slot) <- heap.(child);
      heap_sink heap size last child)

let[@zero_alloc] heap_pop (heap @ local) size =
  let first : int = heap.(0) in
  heap_sink heap size heap.(size) 0;
  first

(* The variables that each variable's type mentions, by their positions in
   the order the variables were made. *)
type graph = {
  positions : (int, int) Hashtbl.t;
  dependencies : int list array;
  (* How many variables mention each one. *)
  users : int array;
  (* The last variable found to mention each one. *)
  seen : int array;
  (* No type mentions its own variable or a later one. *)
  mutable already_ordered : bool;
}

let add_dependency graph owner dependency =
  let { dependencies; users; seen; _ } = graph in
  if seen.(dependency) <> owner then (
    seen.(dependency) <- owner;
    dependencies.(owner) <- dependency :: dependencies.(owner);
    users.(dependency) <- users.(dependency) + 1;
    if dependency >= owner then graph.already_ordered <- false)

let rec add_dependencies core graph owner term =
  Term.tick core;
  match term with
  | Term.Meta meta ->
      Option.iter
        (add_dependency graph owner)
        (Hashtbl.find_opt graph.positions meta)
  | Term.App (left, right) | Term.Pi (_, left, right) ->
      add_dependencies core graph owner left;
      add_dependencies core graph owner right
  | Term.Lam (_, body)
  | Term.Proj (body, _, _)
  | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body) ->
      add_dependencies core graph owner body
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      ()

let graph_of e ctx entries =
  let count = Array.length entries in
  let positions = Hashtbl.create count in
  Array.iteri
    (fun index (meta, _, _) -> Hashtbl.add positions meta index)
    entries;
  let graph =
    {
      positions;
      dependencies = Array.make count [];
      users = Array.make count 0;
      seen = Array.make count (-1);
      already_ordered = true;
    }
  in
  Array.iteri
    (fun index (_, _, type_) ->
      add_dependencies e.Session.core graph index
        (Session.quote_type e ctx type_))
    entries;
  graph

(* Build the telescope from the end. The last binder is the latest one with
   no remaining users. *)
let sort e token entries { dependencies; users; _ } =
  let count = Array.length entries in
  let ready = Array.make count 0 in
  let size = ref 0 in
  let push index =
    heap_push ready !size index;
    incr size
  in
  let release dependency =
    Term.tick e.Session.core;
    users.(dependency) <- users.(dependency) - 1;
    if users.(dependency) = 0 then push dependency
  in
  Array.iteri (fun index count -> if count = 0 then push index) users;
  let remaining = ref count in
  let ordered = ref [] in
  while !size > 0 do
    Term.tick e.core;
    decr size;
    let index = heap_pop ready !size in
    decr remaining;
    ordered := entries.(index) :: !ordered;
    List.iter release dependencies.(index)
  done;
  if !remaining <> 0 then
    Session.fail e token "cyclic generalization dependency";
  !ordered

(* Quote each variable's type once and collect its dependencies. Creation
   order is already valid unless a type mentions itself or a later variable.
   Otherwise a late dependency moves before its first user without moving an
   unrelated binder ahead of that user. *)
let order_variables e ctx token variables =
  match variables with
  | [] | [ _ ] -> variables
  | _ ->
      let entries = Array.of_list variables in
      let graph = graph_of e ctx entries in
      if graph.already_ordered then variables else sort e token entries graph
