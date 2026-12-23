let iter_defs, iter_definition, constructor_type =
  Positivity_graph.(iter_defs, iter_definition, constructor_type)

(* The definitions between [start] and the last one that can carry
   occurrences, each with the definitions it mentions. *)
let mentions_since (e : Session.state) start =
  let created = Term.global_count e.core - start in
  let mentions id =
    let found = ref [] in
    iter_definition e id (iter_defs (fun other -> found := other :: !found));
    (id, !found)
  in
  List.init created (fun k -> start + k)
  |> List.filter (Positivity_graph.analysable e)
  |> List.map mentions

(* Whether a definition may belong to the group that starts with the datatype
   [first]. Module copies and lifted lets may also have been created before
   the first header. Keep them transparent unless they mention a
   definition from that header onwards. *)
let is_candidate (e : Session.state) first (id, mentioned) =
  id > first
  || Session.copied_from e.session id < 0
     && not (Session.Ids.mem e.session.let_values id)
  || List.exists (fun other -> other >= first) mentioned

(* The mentions among the candidates, in both directions. *)
let links (e : Session.state) (members : Session.positivity_member list)
    mentions =
  let first = (List.hd members).Session.member in
  let candidates = Hashtbl.create 16 in
  let add id = Hashtbl.replace candidates id () in
  List.iter (fun member -> add member.Session.member) members;
  List.iter
    (fun ((id, _) as entry) -> if is_candidate e first entry then add id)
    mentions;
  let linked = Hashtbl.create 16 in
  let link a b =
    let earlier = Option.value ~default:[] (Hashtbl.find_opt linked a) in
    Hashtbl.replace linked a (b :: earlier)
  in
  let mention owner other =
    if other <> owner && Hashtbl.mem candidates other then (
      link owner other;
      link other owner)
  in
  List.iter
    (fun (id, found) ->
      if Hashtbl.mem candidates id then List.iter (mention id) found)
    mentions;
  List.iter
    (fun { Session.member = id; written; _ } ->
      let info = Option.get (Session.datatype_of e id) in
      Array.iteri
        (fun ordinal constructor ->
          iter_defs (mention id)
            (constructor_type e written ordinal constructor))
        info.Term.constructors)
    members;
  linked

(* What can be reached from [roots] over the links. *)
let reachable linked roots =
  let reached = Hashtbl.create 16 in
  let rec visit = function
    | [] -> ()
    | id :: rest when Hashtbl.mem reached id -> visit rest
    | id :: rest ->
        Hashtbl.replace reached id ();
        let next = Option.value ~default:[] (Hashtbl.find_opt linked id) in
        visit (List.rev_append next rest)
  in
  visit roots;
  reached

(* The functions of the group that can lie on a walk through one of its
   datatypes: those linked to a datatype by mentions in either direction.
   A completed declaration outside the block has already advanced
   [start]. A signature in the block can precede the first datatype
   without mentioning it. Its argument nodes still carry occurrences
   from the datatype back to itself. *)
let linked_functions e start (members : Session.positivity_member list) =
  let mentions = mentions_since e start in
  let reached =
    reachable (links e members mentions)
      (List.map (fun member -> member.Session.member) members)
  in
  let function_of (id, _) =
    if Hashtbl.mem reached id then
      Option.map
        (fun (fn, tree) -> (id, fn, tree))
        (Positivity_graph.analysable_function e id)
    else None
  in
  List.filter_map function_of mentions
