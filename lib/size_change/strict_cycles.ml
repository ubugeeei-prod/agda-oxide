(* Select one argument slot per function such that no call increases it.
   Even at cutoff zero composition preserves a strict step there and [best]
   keeps it, so any cycle through such a step has a usable strict diagonal.
   Cycles without a strict step need a second selection of their own. *)

type calls = ((int * int) * Matrix.t list) list

type node = {
  id : int;
  mutable incoming : edge list;
  mutable outgoing : edge list;
  mutable slot : int;  (** The selected argument, or -1. *)
  mutable group : int;  (** The root of its component, or a mark below. *)
}

and edge = { peer : node; relation : Matrix.t }

let unvisited = -1
let finished = -2

(* This selection does not work. Another slot may. *)
exception Blocked

(* The search leaves the bounds within which it is worthwhile. *)
exception Limit

type search = {
  first : int;  (** The least slot to select. *)
  mutable budget : int;
  spend : int -> unit;
}

let charge search n =
  if n > search.budget then raise Limit;
  search.budget <- search.budget - n;
  search.spend n

let read_calls search (calls : calls) =
  let nodes = Hashtbl.create 64 in
  let node id =
    if id < 0 then raise Limit;
    match Hashtbl.find_opt nodes id with
    | Some node -> node
    | None ->
        let node =
          { id; incoming = []; outgoing = []; slot = -1; group = unvisited }
        in
        Hashtbl.add nodes id node;
        node
  in
  List.iter
    (fun ((caller, callee), relations) ->
      let caller = node caller and callee = node callee in
      List.iter
        (fun relation ->
          charge search 1;
          if Matrix.columns relation > 64 || Matrix.rows relation > 64 then
            raise Limit;
          callee.incoming <- { peer = caller; relation } :: callee.incoming;
          caller.outgoing <- { peer = callee; relation } :: caller.outgoing)
        relations)
    calls;
  nodes

let preserves order =
  order <> Order.unknown && (Order.depth_of order = 0 || Order.decreasing order)

(* Select [slot] and follow the calls backwards, taking for each caller the
   first parameter that the slot does not increase. *)
let rec assign search node slot =
  node.slot <- slot;
  List.iter
    (fun { peer = caller; relation } ->
      let columns = Matrix.columns relation in
      charge search (columns + 1);
      if slot >= Matrix.rows relation then raise Blocked;
      let kept parameter = preserves (Matrix.get relation slot parameter) in
      if caller.slot < 0 then
        let rec choose parameter =
          if parameter >= columns then raise Blocked
          else if kept parameter then assign search caller parameter
          else choose (parameter + 1)
        in
        choose search.first
      else if not (kept caller.slot) then raise Blocked)
    node.incoming

let is_weak search ~caller ~callee relation =
  charge search 1;
  not (Order.decreasing (Matrix.get relation callee.slot caller.slot))

(* Kosaraju on the calls with no strict decrease. Every remaining closed
   path lies entirely inside one of these components. [order] and [inner]
   accumulate the finished nodes and the calls inside a component. A nested
   selection stops at the first such call. *)
let rec finish search order node =
  if node.slot < 0 then raise Blocked;
  if node.group <> unvisited then order
  else (
    node.group <- finished;
    node
    :: List.fold_left
         (fun order { peer; relation } ->
           if is_weak search ~caller:node ~callee:peer relation then
             finish search order peer
           else order)
         order node.outgoing)

let rec collect search ~nested ~root inner node =
  if node.group <> finished then inner
  else (
    node.group <- root;
    List.fold_left
      (fun inner { peer; relation } ->
        if not (is_weak search ~caller:peer ~callee:node relation) then inner
        else
          let inner = collect search ~nested ~root inner peer in
          if peer.group <> root then inner
          else if nested then raise Blocked
          else ((peer.id, node.id), [ relation ]) :: inner)
      inner node.incoming)

(* Try the slots of the first caller from the last. Within a selection, the
   weak cycles of a component must have a proof without weak cycles. *)
let rec prove search ~nested (calls : calls) =
  let nodes = read_calls search calls in
  let select start slot =
    charge search (3 * Hashtbl.length nodes);
    Hashtbl.iter
      (fun _ node ->
        node.slot <- -1;
        node.group <- unvisited)
      nodes;
    assign search start slot;
    let order =
      Hashtbl.fold (fun _ node order -> finish search order node) nodes []
    in
    List.iter
      (fun node ->
        match collect search ~nested ~root:node.id [] node with
        | [] -> ()
        | inner -> prove search ~nested:true inner)
      order
  in
  let rec trial start slot =
    if slot < search.first then raise Blocked;
    try select start slot with Blocked -> trial start (slot - 1)
  in
  match calls with
  | ((caller, _), seed :: _) :: _ ->
      trial (Hashtbl.find nodes caller) (Matrix.columns seed - 1)
  | _ -> raise Blocked

let hold ~first ~spend calls =
  match prove { first; budget = 131_072; spend } ~nested:false calls with
  | () -> true
  | exception (Limit | Blocked) -> false
