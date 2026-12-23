(* Size constraints that share a metavariable are solved together. *)

type ('source, 'spine) member = {
  source : 'source;
  solver : Size_solver.constraint_;
  metas : (int * 'spine) list;
      (** The metavariables that the constraint mentions, with the spines they
          are applied to. *)
}

type ('source, 'spine) cluster = {
  ids : int list;  (** In increasing order, without repetition. *)
  members : ('source, 'spine) member list;
}

(* Constraints without metavariables form one cluster. *)
let shares ids cluster =
  (ids = [] && cluster.ids = [])
  || List.exists (fun id -> List.mem id cluster.ids) ids

(* The members of a cluster under construction are in reverse order. *)
let add clusters member =
  let ids = List.map fst member.metas in
  let joined, others = List.partition (shares ids) clusters in
  {
    ids =
      List.sort_uniq Int.compare (ids @ List.concat_map (fun c -> c.ids) joined);
    members = member :: List.concat_map (fun c -> c.members) joined;
  }
  :: others

(* The clusters of [members]. A copattern's local size hypothesis may refer
   to an earlier cluster. Merging a later comparison into that cluster moves
   it in the list. Restore creation order by its oldest metavariable. *)
let of_members members =
  let oldest = function
    | { ids = []; _ } -> max_int
    | { ids = id :: _; _ } -> id
  in
  List.fold_left add [] members
  |> List.rev
  |> List.stable_sort (fun a b -> Int.compare (oldest a) (oldest b))
  |> List.map (fun cluster ->
         { cluster with members = List.rev cluster.members })
