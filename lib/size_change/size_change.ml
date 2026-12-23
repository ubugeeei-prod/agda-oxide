include Order
include Matrix

type order = Order.t
type matrix = Matrix.t

let matrix, matrix_rows = Matrix.(init, of_rows)
let compare_information = Matrix.compare

(* {1 Favorites}

   Agda's [Favorites]: a list of matrices none of which is less informative
   than another, in Agda's order, since a tie keeps the one already there. *)

(* [compareWithFavorites]: [Some kept] without the matrices that [matrix]
   is below, or [None] when one of them is at most [matrix]. *)
let compare_with matrix favorites =
  let rec loop kept = function
    | [] -> Some (List.rev kept)
    | other :: rest -> (
        match compare_information matrix other with
        | Less | Less_equal -> loop kept rest
        | Equal | Greater_equal | Greater -> None
        | Any -> loop (other :: kept) rest)
  in
  loop [] favorites

let insert matrix favorites =
  match compare_with matrix favorites with
  | Some kept -> matrix :: kept
  | None -> favorites

(* [Fav.union]: insert the first list's matrices, from the last, into the
   second. *)
let union first second = List.fold_right insert first second

(* [compareFavorites]: the new matrices that no old one is at most, and the
   old ones that none of those is below. *)
let compare_favorites fresh old =
  let rec loop kept old = function
    | [] -> (List.rev kept, old)
    | matrix :: rest -> (
        match compare_with matrix old with
        | Some old -> loop (matrix :: kept) old rest
        | None -> loop kept old rest)
  in
  loop [] old fresh

(* {1 Call graphs} *)

(* Calls by caller and callee, in increasing order of the pair, as Agda's
   graph maps iterate. A closure can relate every pair in its component. *)
module Pairs = struct
  include Map.MakePortable (struct
    type t = int * int

    let compare (a, b) (c, d) =
      match Int.compare a c with 0 -> Int.compare b d | order -> order
  end)

  module Callers = Map.MakePortable (Int)

  (* The entries of each caller, in callee order. *)
  let by_caller pairs =
    fold
      (fun (caller, callee) value callers ->
        Callers.update caller
          (fun rest -> Some ((callee, value) :: Option.value rest ~default:[]))
          callers)
      pairs (Callers.of_list [])
    |> Callers.map List.rev
end

type t = {
  cutoff : int;
  max_edges : int;
  max_compositions : int;
  (* The calls recorded, as Agda's call graph keeps them. *)
  mutable calls : matrix list Pairs.t;
  mutable count : int;
  mutable compositions : int;
}

(* Each round composes every original call with every call found so far,
   as Agda does, so the work is bounded apart from the calls kept. *)
let create ?(cutoff = 0) ?(max_edges = 20_000) ?(max_compositions = 1_000_000)
    () =
  if max_edges < 0 then invalid_arg "Size_change.create: negative limit";
  if cutoff < 0 then invalid_arg "Size_change.create: negative cutoff";
  {
    cutoff;
    max_edges;
    max_compositions;
    calls = Pairs.of_list [];
    count = 0;
    compositions = 0;
  }

let edges graph = graph.count

(* A proof visits each call a few times for each argument that it tries. The
   bound leaves room for that and stays proportional to the calls. *)
let search_budget count = Int.max (Int.min 131_072 (1024 * count)) (64 * count)

let strict_cycles ~first ~spend graph =
  let calls = graph.calls in
  first >= 0 && graph.count <= 16_384
  && Strict_cycles.hold ~first ~spend
       ~budget:(search_budget graph.count)
       (Pairs.bindings calls)
  && calls == graph.calls

let charge graph amount =
  graph.count <- graph.count + amount;
  if graph.count > graph.max_edges then raise Resource_exhausted

let add graph ~caller ~callee relation =
  let pair = (caller, callee) in
  let favorites = Option.value (Pairs.find_opt pair graph.calls) ~default:[] in
  match compare_with relation favorites with
  | Some kept ->
      charge graph 1;
      graph.calls <- Pairs.add pair (relation :: kept) graph.calls
  | None -> ()

(* [composeWith]: for each caller, the original calls in callee order, then
   the found calls from that callee in callee order. Products for the same
   pair are joined with [Fav.union], the later into the earlier. *)
let compose_with graph found =
  let callers = Pairs.by_caller found in
  let compose first second =
    graph.compositions <- graph.compositions + 1;
    if graph.compositions > graph.max_compositions then raise Resource_exhausted;
    Matrix.compose ~cutoff:graph.cutoff ~first ~second
  in
  let products firsts seconds =
    List.fold_left
      (fun products first ->
        List.fold_left
          (fun products second -> insert (compose first second) products)
          products seconds)
      [] firsts
  in
  Pairs.fold
    (fun (caller, middle) firsts composed ->
      List.fold_left
        (fun composed (callee, seconds) ->
          let products = products firsts seconds in
          Pairs.update (caller, callee)
            (function
              | None -> Some products
              | Some earlier -> Some (union products earlier))
            composed)
        composed
        (Option.value (Pairs.Callers.find_opt middle callers) ~default:[]))
    graph.calls (Pairs.of_list [])

(* Agda's [combineNewOld] on graphs, and whether it adds anything. A pair
   found for the first time is kept as found but empty, and filled in the
   next round. *)
let combine_new_old graph composed found =
  let fresh = ref false in
  let combined =
    Pairs.merge
      (fun _ products old ->
        match (products, old) with
        | Some products, Some old ->
            let kept, old = compare_favorites products old in
            if kept <> [] then (
              fresh := true;
              charge graph (List.length kept));
            Some (kept @ old)
        | Some products, None ->
            if products <> [] then fresh := true;
            Some []
        | None, old -> old)
      composed found
  in
  (combined, !fresh)

(* Agda's [complete]: compose the original calls with those found so far,
   [completionStep], until a round finds nothing new. Composition with a
   cutoff is not associative, so the order of the products is Agda's: the
   original call first, then the found one. *)
let complete graph =
  let rec round found =
    let found, fresh = combine_new_old graph (compose_with graph found) found in
    if fresh then round found else found
  in
  round graph.calls

(* Agda's [terminates]: every idempotent call from a function to itself in
   the completed graph decreases an argument in its own position. *)
let check graph =
  let cutoff = graph.cutoff in
  let completed = complete graph in
  Pairs.fold
    (fun (caller, callee) matrices failing ->
      if
        caller = callee
        && List.exists
             (fun matrix -> idempotent ~cutoff matrix && not (decreases matrix))
             matrices
      then
        match failing with
        | Some other when other <= caller -> failing
        | _ -> Some caller
      else failing)
    completed None
