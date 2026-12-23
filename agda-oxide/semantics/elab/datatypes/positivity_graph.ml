(* The occurrence semiring ([Agda.TypeChecking.Positivity.Occurrence]):
   [plus] combines alternative walks and [times] the edges of a walk. *)
let plus left right =
  match (left, right) with
  | Session.Mixed, _ | _, Session.Mixed -> Session.Mixed
  | Session.Unused, other | other, Session.Unused -> other
  | Session.Just_neg, Session.Just_neg -> Session.Just_neg
  | Session.Just_neg, _ | _, Session.Just_neg -> Session.Mixed
  | Session.Guard_pos, other | other, Session.Guard_pos -> other
  | Session.Strict_pos, other | other, Session.Strict_pos -> other
  | Session.Just_pos, Session.Just_pos -> Session.Just_pos

let times left right =
  match (left, right) with
  | Session.Unused, _ | _, Session.Unused -> Session.Unused
  | Session.Mixed, _ | _, Session.Mixed -> Session.Mixed
  | Session.Just_neg, Session.Just_neg -> Session.Just_pos
  | Session.Just_neg, _ | _, Session.Just_neg -> Session.Just_neg
  | Session.Just_pos, _ | _, Session.Just_pos -> Session.Just_pos
  | Session.Guard_pos, _ | _, Session.Guard_pos -> Session.Guard_pos
  | Session.Strict_pos, Session.Strict_pos -> Session.Strict_pos

(* Not strictly positive: upstream's [o <= JustPos]. *)
let not_strictly_positive = function
  | Session.Mixed | Session.Just_neg | Session.Just_pos -> true
  | Session.Strict_pos | Session.Guard_pos | Session.Unused -> false

(* Where an occurrence stands, for diagnostics: upstream's [Where]. *)
type where_ =
  | Left_of_arrow
  | Def_arg of int * int
  | Under_inf
  | Var_arg of int
  | Meta_arg
  | Con_arg_type of int
  | Con_endpoint of int
  | Ind_arg_type of int
  | Matched
  | Is_index
  | In_def_of of int

(* What a variable of a scanned definition stands for: one of its
   arguments, a value bound in its case tree, which occurs wherever the
   variable does, or nothing that the graph tracks. *)
type entry = Argument of int | Alias of Term.term * entry list * int | Other

(* An edge of the graph. [before] and [after] are upstream's [OccursWhere]
   halves, innermost first: where the occurrence stands before and after
   its target was chosen. [site] is the constructor whose type holds it,
   or -1. *)
type edge = {
  source : int;
  target : int;
  mutable label : Session.occurrence;
  mutable before : where_ list;
  mutable after : where_ list;
  mutable site : int;
}

(* The occurrence graph of one block. Node keys are [(id, -1)] for a
   definition and [(id, i)] for its argument [i]. *)
type graph = {
  solving : bool;
  members : (int, unit) Hashtbl.t;
  nodes : (int * int, int) Hashtbl.t;
  mutable keys : (int * int) array;
  mutable count : int;
  edges : (int * int, edge) Hashtbl.t;
  infinity : int;
  first_open : int;
}

(* Where the scan stands: the target node, the label so far, the argument
   positions outside the block whose occurrences still multiply it, and the
   trail for diagnostics. The positions are looked up only when something
   occurs under them, so a function is analysed only if an occurrence
   passes through it. *)
type at = {
  target : int;
  known : Session.occurrence;
  unresolved : (int * int) list;
  trail_before : where_ list;
  trail_after : where_ list;
  site : int;
}

let node g key =
  match Hashtbl.find_opt g.nodes key with
  | Some index -> index
  | None ->
      let index = g.count in
      if index = Array.length g.keys then (
        let grown = Array.make (max 16 (2 * index)) (0, 0) in
        Array.blit g.keys 0 grown 0 index;
        g.keys <- grown);
      g.keys.(index) <- key;
      g.count <- index + 1;
      Hashtbl.replace g.nodes key index;
      index

(* Two edges between the same nodes: upstream's [mergeEdges], which keeps
   the trail of the edge that decides the label. *)
let merge edge label before after site =
  let take () =
    edge.label <- label;
    edge.before <- before;
    edge.after <- after;
    edge.site <- site
  in
  match (edge.label, label) with
  | Session.Mixed, _ -> ()
  | _, Session.Mixed -> take ()
  | _, Session.Unused -> ()
  | Session.Unused, _ -> take ()
  | Session.Just_neg, Session.Just_neg -> ()
  | _, Session.Just_neg ->
      take ();
      edge.label <- Session.Mixed
  | Session.Just_neg, _ -> edge.label <- Session.Mixed
  | _, Session.Just_pos -> take ()
  | Session.Just_pos, _ -> ()
  | _, Session.Strict_pos -> take ()
  | Session.Strict_pos, _ -> ()
  | Session.Guard_pos, Session.Guard_pos -> ()

let keep at where_ = { at with trail_after = where_ :: at.trail_after }

let mixed at where_ =
  {
    at with
    known = Session.Mixed;
    unresolved = [];
    trail_after = where_ :: at.trail_after;
  }

let factor at occurrence where_ =
  {
    at with
    known = times at.known occurrence;
    trail_after = where_ :: at.trail_after;
  }

let retarget at target known where_ =
  {
    at with
    target;
    known;
    unresolved = [];
    trail_before = at.trail_after @ at.trail_before;
    trail_after = [ where_ ];
  }

(* A datatype guards its arguments; a record or a function does not. *)
let guarding e id =
  match Session.datatype_of e id with
  | Some { Term.record = false; _ } -> Session.Guard_pos
  | _ -> Session.Strict_pos

let projection_owner e id =
  match Session.Ids.find_opt e.Session.session.fields id with
  | Some (owner, _) -> Some owner
  | None -> None

(* How many arguments a definition's type takes. The written binders are
   counted as they stand; only what follows them is evaluated, in case it
   unfolds to more. *)
let arity e id =
  let core = e.Session.core in
  let rec semantic level value =
    Term.tick core;
    match Eval.force core value with
    | Term.VPi (_, _, closure) ->
        semantic (level + 1)
          (Eval.instantiate core closure (Term.VRigid (level, [])))
    | _ -> level
  in
  let rec syntactic level env term =
    Term.tick core;
    match term with
    | Term.Pi (_, _, body) ->
        syntactic (level + 1)
          ({ Term.operand_raw = Term.VRigid (level, []) } :: env)
          body
    | _ -> semantic level (Eval.eval core env term)
  in
  syntactic 0 [] (Term.global core id).Term.type_

(* A function whose occurrences can be computed, with its case tree: it
   has a definition in scope and is not a projection, whose occurrences
   are fixed. *)
let analysable_function e id =
  let global = Term.global e.Session.core id in
  match global.Term.definition with
  | Term.Function ({ Term.tree = Some tree; _ } as fn)
    when (not global.sealed) && projection_owner e id = None ->
      Some (fn, tree)
  | _ -> None

let analysable e id = Option.is_some (analysable_function e id)

(* The type of constructor [ordinal] to read occurrences from: the type as
   written when the member keeps it, else the stored one. *)
let constructor_type e written ordinal constructor =
  if ordinal < Array.length written then written.(ordinal)
  else (Term.global e.Session.core constructor).Term.type_

(* The definitions [term] mentions. *)
let rec iter_defs (on_def @ local) term =
  match term with
  | Term.Def id -> on_def id
  | Term.Var _ | Term.Con _ | Term.Meta _ | Term.Lit _ | Term.Sort _ -> ()
  | Term.Lam (_, body) -> iter_defs on_def body
  | Term.Pi (_, domain, codomain) ->
      iter_defs on_def domain;
      iter_defs on_def codomain
  | Term.App (fn, a) ->
      iter_defs on_def fn;
      iter_defs on_def a
  | Term.Proj (record, _, _) -> iter_defs on_def record

(* The terms of a function's definition, and the field functions of a
   definition by copatterns. *)
let iter_definition e id (on_term @ local) =
  let rec walk = function
    | Term.Body term -> on_term term
    | Term.Bind rest -> walk rest
    | Term.Bound (term, rest) ->
        on_term term;
        walk rest
    | Term.Split { branches; _ } ->
        Iarray.iter
          (function Some (_, subtree) -> walk subtree | None -> ())
          branches [@nontail]
    | Term.Split_literal { cases; fallback; _ } ->
        Iarray.iter (fun (_, subtree) -> walk subtree) cases;
        walk fallback
    | Term.Unreachable -> ()
    | Term.Copattern { fields; _ } ->
        Iarray.iter
          (fun field -> if field <> Term.erased then on_term (Term.Def field))
          fields [@nontail]
  in
  match analysable_function e id with
  | Some (_, tree) -> walk tree [@nontail]
  | None -> ()

let graph ?(first_open = 0) ?(solving = false) e members =
  let table = Hashtbl.create 16 in
  List.iter (fun id -> Hashtbl.replace table id ()) members;
  {
    solving;
    members = table;
    first_open;
    nodes = Hashtbl.create 64;
    keys = [||];
    count = 0;
    edges = Hashtbl.create 64;
    infinity =
      (match Session.builtin e "INFINITY" with Some id -> id | None -> -1);
  }

(* Agda's [isCoinductiveProjection] asks whether a field, after dropping
   the parameters and record argument, mentions a definition in the
   record's cyclic component. The backward search has already marked
   every node that can reach the record. Following outgoing edges within
   that set gives precisely its component. Keep only the field verdicts. *)
let mark_guarding_projections e g id goal outgoing value queue =
  let component = Hashtbl.create 8 in
  let enqueue v =
    if value.(v) <> Session.Unused && not (Hashtbl.mem component v) then (
      Hashtbl.add component v ();
      Queue.add v queue)
  in
  enqueue goal;
  while not (Queue.is_empty queue) do
    let v = Queue.pop queue in
    List.iter
      (fun (edge : edge) ->
        Term.tick e.Session.core;
        if edge.label <> Session.Unused then enqueue edge.target)
      outgoing.(v)
  done;
  let rec drop count = function
    | Term.Pi (_, _, body) when count > 0 -> drop (count - 1) body
    | term -> term
  in
  let info = Option.get (Session.datatype_of e id) in
  Array.iter
    (fun projection ->
      let field = (Term.global e.core projection).Term.type_ in
      iter_defs
        (fun other ->
          Term.tick e.core;
          match Hashtbl.find_opt g.nodes (other, -1) with
          | Some v when Hashtbl.mem component v ->
              Session.Ids.replace e.session.guarding_projections projection ()
          | _ -> ())
        (drop (info.Term.parameters + 1) field))
    info.projections

(* How each argument of each target occurs in it: the sum over the walks
   from the argument's node to the target's node. A backward search from
   each target labels the nodes with walks to the target; a label only
   grows, and each can grow four times. Also the walks from every target
   back to itself. The labels live in one array, and each search resets
   only the nodes it reached, so a search costs what it reaches. *)
let closure e g targets =
  let count = g.count in
  let incoming = Array.make count [] and outgoing = Array.make count [] in
  Hashtbl.iter
    (fun _ (edge : edge) ->
      incoming.(edge.target) <- edge :: incoming.(edge.target);
      outgoing.(edge.source) <- edge :: outgoing.(edge.source))
    g.edges;
  let value = Array.make count Session.Unused in
  let queue = Queue.create () in
  List.map
    (fun (id, arity) ->
      let goal = Hashtbl.find g.nodes (id, -1) in
      let reached = ref [ goal ] in
      value.(goal) <- Session.Strict_pos;
      Queue.add goal queue;
      while not (Queue.is_empty queue) do
        let w = Queue.pop queue in
        List.iter
          (fun (edge : edge) ->
            Term.tick e.Session.core;
            let v = edge.source in
            let candidate = plus value.(v) (times edge.label value.(w)) in
            if candidate <> value.(v) then (
              if value.(v) = Session.Unused then reached := v :: !reached;
              value.(v) <- candidate;
              Queue.add v queue))
          incoming.(w)
      done;
      let occurrences =
        Array.init arity (fun i ->
            match Hashtbl.find_opt g.nodes (id, i) with
            | Some index -> value.(index)
            | None -> Session.Unused)
      in
      let loop =
        List.fold_left
          (fun loop (edge : edge) ->
            plus loop (times edge.label value.(edge.target)))
          Session.Unused outgoing.(goal)
      in
      if loop <> Session.Unused && Session.Ids.mem e.session.coinductive id then
        mark_guarding_projections e g id goal outgoing value queue;
      List.iter (fun v -> value.(v) <- Session.Unused) !reached;
      (id, occurrences, loop))
    targets

let name e id = Term.short_name (Term.global e.Session.core id).Term.name

let nth = function
  | 0 -> "first"
  | 1 -> "second"
  | 2 -> "third"
  | n -> string_of_int (n + 1) ^ "th"

let describe e = function
  | Left_of_arrow -> "to the left of an arrow"
  | Def_arg (id, i) -> "in the " ^ nth i ^ " argument of " ^ name e id
  | Under_inf -> "under ∞"
  | Var_arg i ->
      "in an argument of a bound variable at position " ^ string_of_int i
      ^ " which uses its argument with polarity *"
  | Meta_arg -> "in an argument of a metavariable"
  | Con_arg_type c -> "in the type of the constructor " ^ name e c
  | Con_endpoint c ->
      "in an endpoint of the target of the higher constructor " ^ name e c
  | Ind_arg_type c ->
      "in an index of the target type of the constructor " ^ name e c
  | Matched -> "as matched against"
  | Is_index -> "as an index"
  | In_def_of id -> "in the definition of " ^ name e id

(* Upstream shows one arrow of a trail: the outermost after the target was
   chosen, and none before. Trails here are innermost first. *)
let without_arrows trail = List.filter (fun w -> w <> Left_of_arrow) trail

let outermost_arrow trail =
  let rec go = function
    | [] -> ([], false)
    | w :: rest ->
        let rest, seen = go rest in
        if w = Left_of_arrow then
          if seen then (rest, true) else (w :: rest, true)
        else (w :: rest, seen)
  in
  fst (go trail)

(* One edge of the reported walk: the verb that introduces it and its
   text. *)
let describe_edge e edge =
  let after = outermost_arrow edge.after in
  let verb, text =
    match List.rev after with
    | [ In_def_of id; Is_index ] -> ("is", "an index of " ^ name e id)
    | _ -> ("occurs", String.concat " " (List.map (describe e) after))
  in
  match without_arrows edge.before with
  | [] -> (verb, text)
  | before ->
      ( verb,
        text ^ " (" ^ String.concat " " (List.map (describe e) before) ^ ")" )

(* The breadth-first distances from [start], and the edge that reaches each
   node first. An edge of [next] leads to the node that [endpoint] gives. *)
let search g start next endpoint =
  let distance = Array.make g.count (-1) and via = Array.make g.count None in
  let queue = Queue.create () in
  distance.(start) <- 0;
  Queue.add start queue;
  while not (Queue.is_empty queue) do
    let node = Queue.pop queue in
    List.iter
      (fun (edge : edge) ->
        let reached = endpoint edge in
        if distance.(reached) < 0 then (
          distance.(reached) <- distance.(node) + 1;
          via.(reached) <- Some edge;
          Queue.add reached queue))
      next.(node)
  done;
  (distance, via)

let sorted_edges g =
  let keys (edge : edge) = (g.keys.(edge.source), g.keys.(edge.target)) in
  Hashtbl.fold (fun _ (edge : edge) edges -> edge :: edges) g.edges []
  |> List.sort (fun a b -> compare (keys a) (keys b))

(* The first of [edges] that is not strictly positive on a shortest walk,
   given the distances of nodes from its start and to its end. *)
let shortest_violation edges from_start to_end =
  List.fold_left
    (fun best (edge : edge) ->
      let before = from_start.(edge.source) and after = to_end.(edge.target) in
      if not_strictly_positive edge.label && before >= 0 && after >= 0 then
        match best with
        | Some (shortest, _) when shortest <= before + after -> best
        | _ -> Some (before + after, edge)
      else best)
    None edges

(* Consecutive edges with the same trail read as one. *)
let rec join_trails = function
  | a :: b :: rest when a.after = b.after -> join_trails (a :: rest)
  | a :: rest -> a :: join_trails rest
  | [] -> []

(* A shortest walk from [goal] back to itself through an edge that is not
   strictly positive, as upstream's [productOfEdgesInBoundedWalk]. *)
let reason g goal =
  let outgoing = Array.make g.count [] and incoming = Array.make g.count [] in
  let edges = sorted_edges g in
  List.iter
    (fun (edge : edge) ->
      outgoing.(edge.source) <- edge :: outgoing.(edge.source);
      incoming.(edge.target) <- edge :: incoming.(edge.target))
    (List.rev edges);
  let from_goal, forward =
    search g goal outgoing (fun (edge : edge) -> edge.target)
  in
  let to_goal, backward =
    search g goal incoming (fun (edge : edge) -> edge.source)
  in
  let via (edges : edge option array) node =
    match edges.(node) with
    | Some edge -> edge
    | None -> raise (Term.Internal "positivity walk")
  in
  let rec walk_to node walk =
    if node = goal then walk
    else
      let edge = via forward node in
      walk_to edge.source (edge :: walk)
  in
  let rec walk_from node =
    if node = goal then []
    else
      let edge = via backward node in
      edge :: walk_from edge.target
  in
  match shortest_violation edges from_goal to_goal with
  | None -> raise (Term.Internal "positivity walk")
  | Some (_, wrong) ->
      let walk = walk_to wrong.source (wrong :: walk_from wrong.target) in
      (wrong, join_trails walk)
