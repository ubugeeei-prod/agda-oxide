(* An order is an immediate code: 0 is unknown, and otherwise the code is
   [((depth + bias) lsl 1) lor usable], so it fits 16 bits. *)
type order = int

let bias = 16384
let limit = bias - 1
let unknown = 0

let[@zero_alloc] decrease ~usable depth =
  let depth =
    if depth > limit then limit else if depth < -limit then -limit else depth
  in
  ((depth + bias) lsl 1) lor if usable then 1 else 0

let le = decrease ~usable:false 0
let lt = decrease ~usable:true 1
let[@inline] [@zero_alloc] depth_of order = (order lsr 1) - bias
let[@zero_alloc] usable order = order land 1 = 1
let depth order = if order = unknown then None else Some (depth_of order)

let[@zero_alloc] decr ~cutoff ~usable depth =
  if depth < -cutoff then unknown
  else if depth > cutoff then decrease ~usable (cutoff + 1)
  else decrease ~usable depth

let[@zero_alloc] increase amount order =
  if order = unknown then unknown
  else decrease ~usable:(usable order) (depth_of order - amount)

let[@zero_alloc] set_usable flag order =
  if order = unknown then unknown else decrease ~usable:flag (depth_of order)

let[@zero_alloc] compose_order ~cutoff left right =
  if left = unknown || right = unknown then unknown
  else
    decr ~cutoff
      ~usable:(usable left || usable right)
      (depth_of left + depth_of right)

let[@zero_alloc] best left right =
  if left = unknown then right
  else if right = unknown then left
  else
    let k = depth_of left and l = depth_of right in
    match (usable left, usable right) with
    | false, true when l > 0 -> right
    | true, false when k > 0 -> left
    | _ -> if l > k then right else left

let[@zero_alloc] worst left right =
  if left = unknown || right = unknown then unknown
  else
    let k = depth_of left and l = depth_of right in
    match (usable left, usable right) with
    | false, true -> if k <= 0 || k <= l then left else right
    | true, false -> if l <= 0 || l <= k then right else left
    | usable, _ -> decrease ~usable (min k l)

let[@zero_alloc] not_worse left right =
  if right = unknown then true
  else
    let k = depth_of right in
    if left = unknown then k < 0
    else k < 0 || (depth_of left >= k && (usable left || not (usable right)))

let[@zero_alloc] decreasing order =
  order <> unknown && usable order && depth_of order > 0

(* Dense cells use two bytes. Sparse rows keep only the known cells, packed
   as their column and code. *)
type sparse = { offsets : int array; entries : int array }
type cells = Dense of string | Sparse of sparse
type matrix = { rows : int; columns : int; cells : cells }

exception Resource_exhausted

let validate_dimensions rows columns =
  if rows < 0 || columns < 0 then
    invalid_arg "Size_change.matrix: negative size"

let[@inline always] uses_dense_rows ~rows ~columns =
  (rows <= 128 && columns <= 128) || columns = 0 || rows <= 16384 / columns

let[@inline] cell_get cells index = String.get_uint16_le cells (index * 2)

let[@inline] cell_set cells index code =
  Bytes.set_uint16_le cells (index * 2) code

let matrix_rows ~rows ~columns (row @ local) =
  validate_dimensions rows columns;
  let write index (push @ local) =
    let previous = ref (-1) in
    row index (stack_ fun column order ->
        if column <= !previous || column >= columns then
          invalid_arg
            "Size_change.matrix_rows: unordered or out-of-range column";
        previous := column;
        push column order)
    [@nontail]
  in
  if uses_dense_rows ~rows ~columns then (
    let cells = Bytes.make (rows * columns * 2) '\000' in
    for index = 0 to rows - 1 do
      let start = index * columns in
      write index (fun column order -> cell_set cells (start + column) order)
    done;
    { rows; columns; cells = Dense (Bytes.unsafe_to_string cells) })
  else (
    if rows >= Sys.max_array_length || columns > max_int lsr 17 then
      raise Resource_exhausted;
    let offsets = Array.make (rows + 1) 0 in
    let entries = ref (Array.make rows 0) in
    let count = ref 0 in
    let push column order =
      if order <> unknown then (
        let length = Array.length !entries in
        if !count = length then (
          if length = Sys.max_array_length then raise Resource_exhausted;
          let capacity = length + min length (Sys.max_array_length - length) in
          let grown = Array.make capacity 0 in
          Array.blit !entries 0 grown 0 length;
          entries := grown);
        !entries.(!count) <- (column lsl 16) lor order;
        incr count)
    in
    for index = 0 to rows - 1 do
      write index push;
      offsets.(index + 1) <- !count
    done;
    {
      rows;
      columns;
      cells = Sparse { offsets; entries = Array.sub !entries 0 !count };
    })

let matrix ~rows ~columns cell =
  validate_dimensions rows columns;
  if not (uses_dense_rows ~rows ~columns) then
    matrix_rows ~rows ~columns (fun row emit ->
        for column = 0 to columns - 1 do
          emit column (cell row column)
        done)
  else
    let cells = Bytes.create (rows * columns * 2) in
    for row = 0 to rows - 1 do
      for column = 0 to columns - 1 do
        cell_set cells ((row * columns) + column) (cell row column)
      done
    done;
    { rows; columns; cells = Dense (Bytes.unsafe_to_string cells) }

let rows matrix = matrix.rows
let columns matrix = matrix.columns

let[@zero_alloc] get matrix row column =
  if row < 0 || row >= matrix.rows || column < 0 || column >= matrix.columns
  then unknown
  else
    match matrix.cells with
    | Dense cells -> cell_get cells ((row * matrix.columns) + column)
    | Sparse { offsets; entries } ->
        let rec search start stop =
          if start >= stop then unknown
          else
            let middle = start + ((stop - start) lsr 1) in
            let entry = Array.unsafe_get entries middle in
            let index = entry lsr 16 in
            if index = column then entry land 0xffff
            else if index < column then search (middle + 1) stop
            else search start middle
        in
        search
          (Array.unsafe_get offsets row)
          (Array.unsafe_get offsets (row + 1))

let visit_row matrix row visit =
  match matrix.cells with
  | Dense cells ->
      let start = row * matrix.columns in
      for column = 0 to matrix.columns - 1 do
        let code = cell_get cells (start + column) in
        if code <> unknown then visit column code
      done
  | Sparse { offsets; entries } ->
      for slot = offsets.(row) to offsets.(row + 1) - 1 do
        let entry = entries.(slot) in
        visit (entry lsr 16) (entry land 0xffff)
      done

(* [first] relates the middle function's arguments to the caller's
   parameters; [second] relates the callee's arguments to the middle
   function's parameters. Agda's [mul] folds [best] over the middle
   parameters in increasing order, from unknown, and [best] keeps its first
   argument on a tie, so the order of the fold is kept. *)
let compose ~cutoff ~first ~second =
  let rows = second.rows and columns = first.columns in
  match (first.cells, second.cells) with
  | Dense left, Dense right when uses_dense_rows ~rows ~columns ->
      let middles = min second.columns first.rows in
      let cells = Bytes.make (rows * columns * 2) '\000' in
      for row = 0 to rows - 1 do
        let output = row * columns in
        for middle = 0 to middles - 1 do
          let outer = cell_get right ((row * second.columns) + middle) in
          if outer <> unknown then
            let input = middle * columns in
            for column = 0 to columns - 1 do
              let inner = cell_get left (input + column) in
              if inner <> unknown then
                let composed = compose_order ~cutoff outer inner in
                let cell = output + column in
                Bytes.set_uint16_le cells (cell * 2)
                  (best (Bytes.get_uint16_le cells (cell * 2)) composed)
            done
        done
      done;
      { rows; columns; cells = Dense (Bytes.unsafe_to_string cells) }
  | _ ->
      let codes = Array.make columns unknown in
      let touched = Array.make columns 0 in
      matrix_rows ~rows ~columns (fun row emit ->
          let count = ref 0 in
          visit_row second row (fun middle outer ->
              if middle < first.rows then
                visit_row first middle (fun column inner ->
                    let old = codes.(column) in
                    let composed = compose_order ~cutoff outer inner in
                    if composed <> unknown then (
                      if old = unknown then (
                        touched.(!count) <- column;
                        incr count);
                      codes.(column) <- best old composed)));
          let emit_column column =
            emit column codes.(column);
            codes.(column) <- unknown
          in
          if !count = 1 then emit_column touched.(0) [@nontail]
          else if !count > 1 then (
            let sorted = Array.sub touched 0 !count in
            Array.sort Int.compare sorted;
            for slot = 0 to !count - 1 do
              emit_column sorted.(slot)
            done))

let equal left right =
  left.rows = right.rows
  && left.columns = right.columns
  &&
  match (left.cells, right.cells) with
  | Dense left, Dense right -> String.equal left right
  | Sparse left, Sparse right ->
      Array.equal Int.equal left.offsets right.offsets
      && Array.equal Int.equal left.entries right.entries
  | _ -> false

(* Visit every cell known in either matrix of the same dimensions, row by
   row and in increasing column order, with both codes. *)
let union left right visit =
  for row = 0 to left.rows - 1 do
    match (left.cells, right.cells) with
    | Dense _, Dense _ ->
        for column = 0 to left.columns - 1 do
          let a = get left row column and b = get right row column in
          if a <> unknown || b <> unknown then visit a b
        done
    | _ ->
        let known = ref [] in
        visit_row left row (fun column _ -> known := column :: !known);
        visit_row right row (fun column _ -> known := column :: !known);
        List.iter
          (fun column -> visit (get left row column) (get right row column))
          (List.sort_uniq Int.compare !known)
  done

let not_worse_matrix left right =
  let result = ref true in
  union left right (fun a b -> if not (not_worse a b) then result := false);
  !result

type comparison = Less | Less_equal | Equal | Greater_equal | Greater | Any

(* Agda's [comparable] on two orders. *)
let compare_order left right =
  if left = unknown && right = unknown then Equal
  else if left = unknown then Less
  else if right = unknown then Greater
  else
    let flag =
      match (usable left, usable right) with
      | false, true -> Less
      | true, false -> Greater
      | _ -> Equal
    and depth =
      let k = depth_of left and l = depth_of right in
      if k < l then Less else if k > l then Greater else Equal
    in
    (* Agda's [orPO]. *)
    match (flag, depth) with
    | Any, _ -> Any
    | Less, Less -> Less
    | (Less | Less_equal | Equal), (Less | Less_equal | Equal) ->
        if flag = Equal && depth = Equal then Equal else Less_equal
    | (Equal | Greater_equal | Greater), (Equal | Greater_equal | Greater) ->
        if flag = Greater && depth = Greater then Greater else Greater_equal
    | _ -> Any

(* Agda's [seqPO], the monoid that folds the cells of a matrix. *)
let sequence left right =
  match (left, right) with
  | Any, _ | _, Any -> Any
  | Equal, other | other, Equal -> other
  | Less, (Less | Less_equal) | Less_equal, Less -> Less
  | Less_equal, Less_equal -> Less_equal
  | Greater_equal, Greater_equal -> Greater_equal
  | Greater, (Greater | Greater_equal) | Greater_equal, Greater -> Greater
  | _ -> Any

let compare_information left right =
  if left.rows <> right.rows || left.columns <> right.columns then Any
  else
    let result = ref Equal in
    union left right (fun a b -> result := sequence !result (compare_order a b));
    !result

let idempotent ~cutoff matrix =
  not_worse_matrix (compose ~cutoff ~first:matrix ~second:matrix) matrix

let decreases matrix =
  let found = ref false in
  for index = 0 to min matrix.rows matrix.columns - 1 do
    if decreasing (get matrix index index) then found := true
  done;
  !found

(* Agda's [Favorites]: a list of matrices none of which is less informative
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

(* Calls by caller and callee, in increasing order of the pair, as Agda's
   graph maps iterate. A component has few functions. *)
module Pairs = struct
  type 'a t = ((int * int) * 'a) list

  let compare (a, b) (c, d) =
    match Int.compare a c with 0 -> Int.compare b d | order -> order

  let find_opt key pairs =
    Option.map snd
      (List.find_opt (fun (other, _) -> compare other key = 0) pairs)

  let rec update key change = function
    | [] -> (
        match change None with Some value -> [ (key, value) ] | None -> [])
    | ((other, value) as pair) :: rest -> (
        match compare key other with
        | 0 -> (
            match change (Some value) with
            | Some value -> (key, value) :: rest
            | None -> rest)
        | order when order < 0 -> (
            match change None with
            | Some value -> (key, value) :: pair :: rest
            | None -> pair :: rest)
        | _ -> pair :: update key change rest)

  let add key value pairs = update key (fun _ -> Some value) pairs

  let fold visit pairs initial =
    List.fold_left
      (fun found (key, value) -> visit key value found)
      initial pairs

  let rec merge combine left right =
    match (left, right) with
    | [], [] -> []
    | (key, value) :: rest, [] ->
        keep combine key (Some value) None (merge combine rest [])
    | [], (key, value) :: rest ->
        keep combine key None (Some value) (merge combine [] rest)
    | (a, x) :: left_rest, (b, y) :: right_rest -> (
        match compare a b with
        | 0 ->
            keep combine a (Some x) (Some y)
              (merge combine left_rest right_rest)
        | order when order < 0 ->
            keep combine a (Some x) None (merge combine left_rest right)
        | _ -> keep combine b None (Some y) (merge combine left right_rest))

  and keep combine key left right rest =
    match combine key left right with
    | Some value -> (key, value) :: rest
    | None -> rest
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
    calls = [];
    count = 0;
    compositions = 0;
  }

let edges graph = graph.count

(* Select one non-increasing slot per function. Even at cutoff zero
   composition preserves a strict step there and [best] keeps it.
   Any cycle through such a step has a usable strict diagonal. *)
type parameter = {
  id : int;
  mutable incoming : (parameter * matrix) list;
  mutable outgoing : (parameter * matrix) list;
  mutable slot : int;
  mutable group : int;
}

let strict_cycles ~first ~spend graph =
  let exception Blocked in
  let exception Limit in
  let budget = ref 131_072 in
  let charge n =
    if n > !budget then raise Limit;
    budget := !budget - n;
    spend n
  in
  let preserves order =
    order <> unknown && (depth_of order = 0 || decreasing order)
  in
  let rec assign n slot =
    n.slot <- slot;
    List.iter
      (fun (p, m) ->
        charge (m.columns + 1);
        if slot >= m.rows then raise Blocked;
        if p.slot < 0 then
          let rec choose i =
            if i >= m.columns then raise Blocked
            else if preserves (get m slot i) then assign p i
            else choose (i + 1)
          in
          choose first
        else if not (preserves (get m slot p.slot)) then raise Blocked)
      n.incoming
  in
  let rec prove second calls =
    let nodes = Hashtbl.create 64 in
    let node id =
      if id < 0 then raise Limit;
      match Hashtbl.find_opt nodes id with
      | Some n -> n
      | None ->
          let n = { id; incoming = []; outgoing = []; slot = -1; group = -1 } in
          Hashtbl.add nodes id n;
          n
    in
    List.iter
      (fun ((caller, callee), ms) ->
        let p = node caller and n = node callee in
        List.iter
          (fun m ->
            charge 1;
            if m.columns > 64 || m.rows > 64 then raise Limit;
            n.incoming <- (p, m) :: n.incoming;
            p.outgoing <- (n, m) :: p.outgoing)
          ms)
      calls;
    let weak p n m =
      charge 1;
      not (decreasing (get m n.slot p.slot))
    in
    (* Kosaraju on the calls with no strict decrease. Every remaining
       closed path lies entirely inside one of these components. *)
    let finish, inner = (ref [], ref []) in
    let rec forward n =
      if n.slot < 0 then raise Blocked;
      if n.group = -1 then (
        n.group <- -2;
        List.iter (fun (p, m) -> if weak n p m then forward p) n.outgoing;
        finish := n :: !finish)
    in
    let rec backward root n =
      if n.group = -2 then (
        n.group <- root.id;
        List.iter
          (fun (p, m) ->
            if weak p n m then (
              backward root p;
              if p.group = root.id then (
                if second then raise Blocked;
                inner := ((p.id, n.id), [ m ]) :: !inner)))
          n.incoming)
    in
    let rec trial n slot =
      if slot < first then raise Blocked;
      try
        charge (3 * Hashtbl.length nodes);
        Hashtbl.iter
          (fun _ p ->
            p.slot <- -1;
            p.group <- -1)
          nodes;
        assign n slot;
        finish := [];
        Hashtbl.iter (fun _ p -> forward p) nodes;
        List.iter
          (fun p ->
            if p.group = -2 then (
              inner := [];
              backward p p;
              if !inner <> [] then prove true !inner))
          !finish
      with Blocked -> trial n (slot - 1)
    in
    match calls with
    | ((start, _), seed :: _) :: _ -> trial (node start) (seed.columns - 1)
    | _ -> raise Blocked
  in
  let calls = graph.calls in
  try
    if first < 0 || graph.count > 512 then raise Limit;
    prove false calls;
    calls == graph.calls
  with Limit | Blocked -> false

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

(* Agda's [complete]: compose the original calls with those found so far,
   [completionStep], until a round finds nothing new. A pair found for the
   first time is kept as found but empty, and filled in the next round, as
   Agda's [combineNewOld] on graphs does. Composition with a cutoff is not
   associative, so the order of the products is Agda's: the original call
   first, then the found one. *)
let complete graph =
  let cutoff = graph.cutoff in
  let original = graph.calls in
  let rec round found =
    (* [composeWith]: for each caller, the original calls in callee order,
       then the found calls from that callee in callee order. Products for
       the same pair are joined with [Fav.union], the later into the
       earlier. *)
    let composed =
      Pairs.fold
        (fun (caller, middle) firsts composed ->
          Pairs.fold
            (fun (from, callee) seconds composed ->
              if from <> middle then composed
              else
                let products =
                  List.fold_left
                    (fun products first ->
                      List.fold_left
                        (fun products second ->
                          graph.compositions <- graph.compositions + 1;
                          if graph.compositions > graph.max_compositions then
                            raise Resource_exhausted;
                          insert (compose ~cutoff ~first ~second) products)
                        products seconds)
                    [] firsts
                in
                Pairs.update (caller, callee)
                  (function
                    | None -> Some products
                    | Some earlier -> Some (union products earlier))
                  composed)
            found composed)
        original []
    in
    let fresh = ref false in
    let found =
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
    if !fresh then round found else found
  in
  round original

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
