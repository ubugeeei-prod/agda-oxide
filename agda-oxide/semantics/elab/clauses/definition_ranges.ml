(* As upstream's mutual block, whose metavariables are frozen when it ends:
   a function other than [waiting] is declared without its clauses yet. *)
let mutual_block_open e waiting =
  List.exists (fun (other, _) -> not (List.mem other waiting)) e.Session.pending

(* A synthetic signature shares its token with the clause. Its implicit
   arguments can depend on the type of a later bare definition. A later
   proof whose type is this definition can also constrain its body.
   Check the whole range at group closure, before termination. *)
let inferred_mutual_body e id token mark =
  let rec result = function
    | Term.Def head -> head = id
    | Term.Pi (_, _, body) | Term.App (body, _) ->
        Term.tick e.Session.core;
        result body
    | _ -> false
  in
  match e.Session.pending with
  | _ :: _ :: _ as pending ->
      Term.meta_count e.core > mark
      && List.exists
           (fun (owner, name) ->
             Term.tick e.core;
             if owner = id then name = token
             else result (Term.global e.core owner).Term.type_)
           pending
  | _ -> false

(* The open metavariables of the signature of [id]. *)
let signature_open_count e id =
  List.fold_left
    (fun count (other, first, limit) ->
      if other <> id then count
      else
        let count = ref count in
        for meta = first to limit - 1 do
          if
            not
              (Term.meta_solved e.Session.core meta
              || Term.meta_frozen e.core meta)
          then incr count
        done;
        !count)
    0 e.deferred

(* The remaining clauses of a mutual block can still determine an earlier
   function's signature. Hand its open ranges to the next pending function
   so the last definition checks them before the group is closed. The
   inferred bodies can also have their own deferred range. *)
let signature_ranges e id =
  match e.Session.deferred with
  | [] -> []
  | ranges -> (
      let own, others =
        List.partition (fun (other, _, _) -> other = id) ranges
      in
      let next =
        match e.pending with
        | [] | [ _ ] -> None
        | _
          when own = [] || e.nesting <> 0 || e.defer_local_types
               || signature_open_count e id = 0 ->
            None
        | pending ->
            List.find_map
              (fun (other, _) ->
                if other = id then None
                else
                  match (Term.global e.core other).Term.definition with
                  | Term.Function _ -> Some other
                  | _ -> None)
              pending
      in
      match next with
      | None ->
          e.deferred <- others;
          List.map (fun (_, first, limit) -> (first, limit)) own
      | Some next ->
          e.deferred <-
            List.fold_left
              (fun rest (_, first, limit) -> (next, first, limit) :: rest)
              others own;
          [])
