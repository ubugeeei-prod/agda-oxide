(* The strongly connected components of a group of functions. Agda checks
   each by itself, and a clause is recursive when it mentions a function of
   its own component ([Agda.Termination.RecCheck]). *)
type t = {
  (* The root of each function's component. *)
  component : (int, int) Hashtbl.t;
  (* The roots in the order Agda checks them: each after those it calls. *)
  roots : int list;
  (* The roots of the components with a call inside. *)
  cyclic : (int, unit) Hashtbl.t;
}

let same components id other =
  Hashtbl.find_opt components.component id
  = Hashtbl.find_opt components.component other

(* Tarjan's algorithm over the group, which is bounded by its size.
   [successors] pairs each function with those it mentions. *)
let connected core successors =
  let component = Hashtbl.create 8 and cyclic = Hashtbl.create 8 in
  let table = Hashtbl.create 8 in
  List.iter (fun (id, found) -> Hashtbl.replace table id found) successors;
  let successors_of id = Option.value ~default:[] (Hashtbl.find_opt table id) in
  let index = Hashtbl.create 8 and low = Hashtbl.create 8 in
  let stack = ref [] and roots = ref [] in
  let lower id bound =
    Hashtbl.replace low id (min (Hashtbl.find low id) bound)
  in
  let rec close root =
    match !stack with
    | member :: rest ->
        stack := rest;
        Hashtbl.replace component member root;
        if member <> root then (
          Hashtbl.replace cyclic root ();
          close root)
    | [] -> ()
  in
  let rec connect id =
    let order = Hashtbl.length index in
    Hashtbl.replace index id order;
    Hashtbl.replace low id order;
    stack := id :: !stack;
    List.iter
      (fun next ->
        Term.tick core;
        if not (Hashtbl.mem index next) then (
          connect next;
          lower id (Hashtbl.find low next))
        else if not (Hashtbl.mem component next) then
          lower id (Hashtbl.find index next))
      (successors_of id);
    if Hashtbl.find low id = order then (
      roots := id :: !roots;
      close id;
      if List.mem id (successors_of id) then Hashtbl.replace cyclic id ())
  in
  List.iter
    (fun (id, _) -> if not (Hashtbl.mem index id) then connect id)
    successors;
  { component; roots = List.rev !roots; cyclic }

let find core successors =
  match successors with
  | [ (id, found) ] ->
      (* Most groups are one function. Agda checks it only when it mentions
         itself. The size-change walk would otherwise expand every callee of
         a clause that holds a metavariable and record nothing. *)
      let component = Hashtbl.create 1 and cyclic = Hashtbl.create 1 in
      Hashtbl.replace component id id;
      if List.mem id found then Hashtbl.replace cyclic id ();
      { component; roots = [ id ]; cyclic }
  | _ -> connected core successors
