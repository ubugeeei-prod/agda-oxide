(* A port of Agda 2.8.0's size constraint solver
   (Agda.TypeChecking.SizedTypes.Syntax and .WarshallSolver). Comments name
   the upstream function each definition follows. *)

type cmp = Lt | Le
type expr = Const of int | Rigid of int * int | Infinity | Flex of int * int
type constraint_ = { left : expr; cmp : cmp; right : expr }

exception Resource_exhausted

let plus expr offset =
  match expr with
  | Const n -> Const (n + offset)
  | Rigid (rigid, n) -> Rigid (rigid, n + offset)
  | Flex (flex, n) -> Flex (flex, n + offset)
  | Infinity -> Infinity

let compare_offset n cmp m = match cmp with Le -> n <= m | Lt -> n < m
let if_le cmp yes no = match cmp with Le -> yes | Lt -> no

(* [S.simplify1]: [None] when the constraint is contradictory. [test]
   decides the constraints between rigids and constants. *)
let simplify1 test c =
  let { left; cmp; right } = c in
  let one left cmp right = Some [ { left; cmp; right } ] in
  let holds when_ = if when_ then Some [] else None in
  (* A strict constraint over the offset becomes a weak one after it. *)
  let strict = if_le cmp 0 1 in
  match (left, cmp, right) with
  | _, Le, Infinity -> Some []
  | Const _, Lt, Infinity -> Some []
  | Infinity, Lt, Infinity -> None
  | Rigid (i, _), Lt, Infinity -> test { c with left = Rigid (i, 0) }
  | Flex (x, _), Lt, Infinity -> one (Flex (x, 0)) Lt Infinity
  | Const n, cmp, Const m -> holds (compare_offset n cmp m)
  | Infinity, _, Const _ -> None
  | Rigid (i, n), cmp, Const m ->
      if compare_offset n cmp m then
        test { left = Rigid (i, 0); cmp = Le; right = Const (m - n - strict) }
      else None
  | Flex (x, n), cmp, Const m ->
      if compare_offset n cmp m then
        one (Flex (x, 0)) Le (Const (m - n - strict))
      else None
  | Infinity, _, Rigid _ -> None
  | Const m, cmp, Rigid (i, n) ->
      if compare_offset m cmp n then Some []
      else test { left = Const (m - n); cmp; right = Rigid (i, 0) }
  | Rigid (j, m), cmp, Rigid (i, n) when i = j -> holds (compare_offset m cmp n)
  | Rigid _, _, Rigid _ -> test c
  | Flex (x, m), cmp, Rigid (i, n) ->
      if compare_offset m cmp n then
        one (Flex (x, 0)) Le (Rigid (i, n - m - strict))
      else one (Flex (x, m - n + strict)) Le (Rigid (i, 0))
  | Infinity, Le, Flex (x, _) -> one Infinity Le (Flex (x, 0))
  | Infinity, Lt, Flex _ -> None
  | Const m, cmp, Flex (x, n) ->
      if compare_offset m cmp n then Some []
      else one (Const (m - n + strict)) Le (Flex (x, 0))
  | Rigid (i, m), cmp, Flex (x, n) ->
      if compare_offset m cmp n then one (Rigid (i, 0)) cmp (Flex (x, n - m))
      else one (Rigid (i, m - n)) cmp (Flex (x, 0))
  | Flex (y, m), cmp, Flex (x, n) ->
      if compare_offset m cmp n then one (Flex (y, 0)) cmp (Flex (x, n - m))
      else one (Flex (y, m - n)) cmp (Flex (x, 0))

let consistent c = Option.is_some (simplify1 (fun c -> Some [ c ]) c)

(* Nodes and labels. [X --(R, n)--> Y] means [X R Y + n]. *)
type node = Zero | Top | Rigid_node of int | Flex_node of int
type label = Label of cmp * int

(* [toWeight] on an edge. A missing edge is represented by the lookup. *)
let weight = function Label (Le, w) -> w | Label (Lt, w) -> w - 1
let negative label = weight label < 0

(* [instance Ord Label]. *)
let label_leq left right =
  match (left, right) with
  | Label (Lt, w), Label (Lt, w') | Label (Le, w), Label (Le, w') -> w <= w'
  | Label (Lt, w), Label (Le, w') -> w - 1 <= w'
  | Label (Le, w), Label (Lt, w') -> w + 1 <= w'

let meet left right =
  match (left, right) with
  | Label (Lt, w), Label (Lt, w') -> Label (Lt, min w w')
  | Label (Le, w), Label (Le, w') -> Label (Le, min w w')
  | Label (Lt, w), Label (Le, w') -> Label (Lt, min w (w' + 1))
  | Label (Le, w), Label (Lt, w') -> Label (Lt, min (w + 1) w')

let compose left right =
  match (left, right) with
  | Label (Lt, w), Label (Lt, w') -> Label (Lt, w + w' - 1)
  | Label (cmp, w), Label (cmp', w') ->
      Label ((if cmp = Lt || cmp' = Lt then Lt else Le), w + w')

let node_of_expr = function
  | Const n -> (Zero, n)
  | Rigid (i, n) -> (Rigid_node i, n)
  | Flex (x, n) -> (Flex_node x, n)
  | Infinity -> (Top, 0)

let expr_of_node = function
  | Zero -> Const 0
  | Top -> Infinity
  | Rigid_node i -> Rigid (i, 0)
  | Flex_node x -> Flex (x, 0)

(* A graph keeps at most one edge between two nodes: the meet of those
   inserted. Upstream keeps ordered maps; the solution does not depend on
   the order in which edges are visited. *)
type graph = { edges : (node * node, label) Hashtbl.t; budget : int ref }

let tick graph =
  if !(graph.budget) <= 0 then raise Resource_exhausted;
  decr graph.budget

let create budget = { edges = Hashtbl.create 16; budget }
let lookup graph source target = Hashtbl.find_opt graph.edges (source, target)

let insert graph source target label =
  tick graph;
  let label =
    match lookup graph source target with
    | Some existing -> meet existing label
    | None -> label
  in
  Hashtbl.replace graph.edges (source, target) label

let edge_list graph =
  Hashtbl.fold (fun (s, t) l found -> (s, t, l) :: found) graph.edges []
  |> List.sort compare

let nodes graph =
  Hashtbl.fold (fun (s, t) _ found -> s :: t :: found) graph.edges []
  |> List.sort_uniq compare

let edge_of_constraint { left; cmp; right } =
  let source, n = node_of_expr left and target, m = node_of_expr right in
  (source, target, Label (cmp, m - n))

let graph_of_constraints budget constraints =
  let graph = create budget in
  List.iter
    (fun c ->
      let source, target, label = edge_of_constraint c in
      insert graph source target label)
    constraints;
  graph

(* [transClos]: Floyd-Warshall. Each step reads the graph as it was before
   the step. *)
let transitive_closure graph =
  let all = nodes graph in
  List.iter
    (fun via ->
      let added =
        List.concat_map
          (fun source ->
            match lookup graph source via with
            | None -> []
            | Some first ->
                List.filter_map
                  (fun target ->
                    tick graph;
                    match lookup graph via target with
                    | None -> None
                    | Some second -> Some (source, target, compose first second))
                  all)
          all
      in
      List.iter (fun (s, t, l) -> insert graph s t l) added)
    all

(* [reflClos]: edges [0 → n → n → ∞] for every node. *)
let reflexive_closure graph extra =
  let all = List.sort_uniq compare (extra @ nodes graph) in
  List.iter
    (fun node ->
      insert graph Zero node (Label (Le, 0));
      insert graph node node (Label (Le, 0));
      insert graph node Top (Label (Le, 0)))
    all

let negative_loop graph =
  Hashtbl.fold
    (fun (s, t) label found -> found || (s = t && negative label))
    graph.edges false

let ( let* ) = Result.bind

let simplify_all test constraints =
  let rec collect found = function
    | [] -> Ok (List.rev found)
    | c :: rest -> (
        match simplify1 test c with
        | Some simplified -> collect (List.rev_append simplified found) rest
        | None -> Error "size constraint is inconsistent")
  in
  collect [] constraints

(* [hypGraph]. *)
let hypothesis_graph budget rigids hypotheses =
  let* hypotheses = simplify_all (fun c -> Some [ c ]) hypotheses in
  let graph = graph_of_constraints budget hypotheses in
  reflexive_closure graph (List.map (fun r -> Rigid_node r) rigids);
  transitive_closure graph;
  if negative_loop graph then Error "size hypotheses graph has negative loop"
  else Ok graph

(* [hypConn]. *)
let connection_leq hypotheses source target label =
  if source = target then label_leq (Label (Le, 0)) label
  else
    match lookup hypotheses source target with
    | Some known -> label_leq known label
    | None -> false

(* [implies]: every edge between rigids and constants of [graph] carries at
   most the information of one of [hypotheses]. *)
let implies hypotheses graph =
  List.for_all
    (fun (source, target, label) ->
      (source = Zero && not (negative label))
      || target = Top
      || (match source with Flex_node _ -> true | _ -> false)
      || (match target with Flex_node _ -> true | _ -> false)
      ||
      match lookup hypotheses source target with
      | None -> false
      | Some known -> label_leq known label)
    (edge_list graph)

(* [constraintGraph]. *)
let constraint_graph constraints hypotheses =
  let test c =
    let source, target, label = edge_of_constraint c in
    if connection_leq hypotheses source target label then Some [ c ] else None
  in
  let* constraints =
    Result.map_error
      (fun _ -> "size constraint not consistent with size hypotheses")
      (simplify_all test constraints)
  in
  let graph = graph_of_constraints hypotheses.budget constraints in
  transitive_closure graph;
  if negative_loop graph then Error "size constraint graph has negative loops"
  else if not (implies hypotheses graph) then
    Error "size constraint graph constrains size hypotheses"
  else Ok graph

(* [edgeToLowerBound] and [edgeToUpperBound], ignoring flexible bounds. *)
type bounds = {
  lower : (int * expr) list;
  upper : (int * expr) list;
  finite : int list;
}

let bounds graph =
  let flexible = function Flex _ -> true | _ -> false in
  List.fold_left
    (fun found (source, target, label) ->
      let found =
        match (source, target, label) with
        | Zero, Flex_node x, Label (Le, o) when o >= 0 ->
            { found with lower = (x, Const 0) :: found.lower }
        | Zero, Flex_node x, Label (Lt, o) when o >= 1 ->
            { found with lower = (x, Const 0) :: found.lower }
        | source, Flex_node x, label ->
            let bound = plus (expr_of_node source) (-weight label) in
            if flexible bound then found
            else { found with lower = (x, bound) :: found.lower }
        | _ -> found
      in
      match (source, target, label) with
      | _, Top, Label (Le, _) -> found
      | Flex_node x, Top, Label (Lt, _) ->
          { found with finite = x :: found.finite }
      | Flex_node x, target, label ->
          let bound = plus (expr_of_node target) (weight label) in
          if flexible bound then found
          else { found with upper = (x, bound) :: found.upper }
      | _ -> found)
    { lower = []; upper = []; finite = [] }
    (edge_list graph)

let outgoing graph source =
  List.filter (fun (s, _, _) -> s = source) (edge_list graph)

let incoming graph target =
  List.filter (fun (_, t, _) -> t = target) (edge_list graph)

(* [smallest] and [largest] relative to the hypotheses. *)
let smallest hypotheses candidates =
  if List.mem Zero candidates then [ Zero ]
  else
    List.filter
      (fun n ->
        n <> Top
        && not
             (List.exists
                (fun n' ->
                  n <> n'
                  &&
                  match lookup hypotheses n' n with
                  | Some l -> weight l <= 0
                  | None -> false)
                candidates))
      candidates

let largest hypotheses candidates =
  if List.mem Top candidates then [ Top ]
  else
    List.filter
      (fun n ->
        n <> Zero
        && not
             (List.exists
                (fun n' ->
                  n <> n'
                  &&
                  match lookup hypotheses n n' with
                  | Some l -> weight l <= 0
                  | None -> false)
                candidates))
      candidates

(* [lub'] and [glb']: the unique smallest common successor, or largest
   common predecessor, in the hypotheses. *)
let common hypotheses ~successors (node1, n) (node2, m) =
  let edges node =
    if successors then
      List.map (fun (_, t, l) -> (t, l)) (outgoing hypotheses node)
    else List.map (fun (s, _, l) -> (s, l)) (incoming hypotheses node)
  in
  let first = edges node1 and second = edges node2 in
  let shared =
    List.filter_map
      (fun (node, l1) ->
        Option.map (fun l2 -> (node, l1, l2)) (List.assoc_opt node second))
      first
  in
  let keys = List.map (fun (node, _, _) -> node) shared in
  let chosen =
    if successors then smallest hypotheses keys else largest hypotheses keys
  in
  match chosen with
  | [ n0 ] ->
      let _, l1, l2 = List.find (fun (node, _, _) -> node = n0) shared in
      let offset = max (n + weight l1) (m + weight l2) in
      Some (plus (expr_of_node n0) offset)
  | _ -> None

let lub hypotheses a1 a2 =
  match (a1, a2) with
  | Flex _, _ | _, Flex _ -> invalid_arg "Size_solver.lub"
  | Infinity, _ | _, Infinity -> Some Infinity
  | Const n, Const m -> Some (Const (max n m))
  | Const n, Rigid (j, m) ->
      if m >= n then Some a2
      else common hypotheses ~successors:true (Zero, n) (Rigid_node j, m)
  | Rigid (i, n), Const m ->
      if n >= m then Some a1
      else common hypotheses ~successors:true (Rigid_node i, n) (Zero, m)
  | Rigid (i, n), Rigid (j, m) ->
      if i = j then Some (Rigid (i, max n m))
      else common hypotheses ~successors:true (Rigid_node i, n) (Rigid_node j, m)

let glb hypotheses a1 a2 =
  match (a1, a2) with
  | Flex _, _ | _, Flex _ -> invalid_arg "Size_solver.glb"
  | Infinity, a | a, Infinity -> Some a
  | Const n, Const m -> Some (Const (min n m))
  | Const n, Rigid (i, m) ->
      if n <= m then Some a1
      else common hypotheses ~successors:false (Zero, n) (Rigid_node i, m)
  | Rigid (i, n), Const m ->
      if m <= n then Some a2
      else common hypotheses ~successors:false (Rigid_node i, n) (Zero, m)
  | Rigid (i, n), Rigid (j, m) ->
      if i = j then Some (Rigid (i, min n m))
      else
        common hypotheses ~successors:false (Rigid_node i, n) (Rigid_node j, m)

let valid_offset = function
  | Infinity -> true
  | Const n | Rigid (_, n) | Flex (_, n) -> n >= 0

let truncate_offset = function
  | Infinity -> Infinity
  | Const n -> Const (max n 0)
  | Rigid (i, n) -> Rigid (i, max n 0)
  | Flex (x, n) -> Flex (x, max n 0)

(* [findRigidBelow]: for [i + m] with [m < 0], a node at least [-m] below
   [i] in the hypotheses. *)
let rigid_below hypotheses = function
  | Rigid (i, m) when m < 0 -> (
      let candidates =
        List.filter_map
          (fun (source, _, label) ->
            let offset = weight label in
            if offset <= m then Some (source, offset) else None)
          (incoming hypotheses (Rigid_node i))
      in
      let pick =
        match candidates with
        | [] -> None
        | [ candidate ] -> Some candidate
        | _ ->
            List.fold_left
              (fun best (node, o) ->
                if node = Zero then best
                else
                  match best with
                  | Some (_, o') when o' > o -> best
                  | _ -> Some (node, o))
              None candidates
      in
      match pick with
      | Some (node, o) -> Some (plus (expr_of_node node) (m - o))
      | None -> None)
  | _ -> None

let fold_option f = function
  | [] -> Some None
  | first :: rest ->
      List.fold_left
        (fun found a ->
          match found with
          | Some (Some b) -> Option.map Option.some (f b a)
          | _ -> None)
        (Some (Some first)) rest

(* [solveGraph], preferring the least solution as upstream does when no
   polarities are given. *)
let solve_graph hypotheses graph =
  let { lower; upper; finite } = bounds graph in
  let flexibles =
    List.sort_uniq compare (List.map fst lower @ List.map fst upper @ finite)
  in
  let of_flex x list =
    List.filter_map (fun (y, a) -> if x = y then Some a else None) list
  in
  List.fold_left
    (fun found x ->
      let* found = found in
      let* lb =
        match fold_option (lub hypotheses) (of_flex x lower) with
        | Some l -> Ok (Option.map truncate_offset l)
        | None -> Error "inconsistent lower bound for a size metavariable"
      in
      let* ub =
        match fold_option (glb hypotheses) (of_flex x upper) with
        | Some None -> Ok None
        | Some (Some l) when valid_offset l -> Ok (Some l)
        | Some (Some l) -> (
            match rigid_below hypotheses l with
            | Some l -> Ok (Some l)
            | None -> Error "inconsistent upper bound for a size metavariable")
        | None -> Error "inconsistent upper bound for a size metavariable"
      in
      match (lb, ub) with
      | Some l, _ -> Ok ((x, l) :: found)
      | None, Some u -> Ok ((x, u) :: found)
      | None, None -> Ok found)
    (Ok []) flexibles
  |> Result.map List.rev

let substitute solution expr =
  match expr with
  | Flex (x, n) -> (
      match List.assoc_opt x solution with Some a -> plus a n | None -> expr)
  | _ -> expr

let substitute_constraint solution c =
  {
    c with
    left = substitute solution c.left;
    right = substitute solution c.right;
  }

let rigids_of constraints =
  List.concat_map
    (fun { left; right; _ } ->
      List.filter_map
        (function Rigid (i, _) -> Some i | _ -> None)
        [ left; right ])
    constraints
  |> List.sort_uniq compare

(* [iterateSolver]: solving some metavariables can leave constraints on the
   others that only a second round finds unsolvable (issue 2096). *)
let solve ?(budget = 1_000_000) ~hypotheses constraints =
  let budget = ref budget in
  let* graph = hypothesis_graph budget (rigids_of constraints) hypotheses in
  let rec iterate constraints solution =
    let* g = constraint_graph constraints graph in
    let* found = solve_graph graph g in
    if found = [] then Ok solution
    else
      iterate
        (List.map (substitute_constraint found) constraints)
        (found @ List.map (fun (x, a) -> (x, substitute found a)) solution)
  in
  iterate constraints []
