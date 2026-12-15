let inline_body, inlinable = Termination_inline.(inline_body, inlinable)
let shift, substitute, occurs = Termination_inline.(shift, substitute, occurs)
let mentioned_members = Termination_terms.mentioned_members

(* Check each strongly connected component with its shared size-change
   budget, restoring the original definitions even on a failed check. *)
let check ?(captures = []) e members =
  let core = e.Session.core in
  let group_member = Termination_terms.group_member in
  let group = Termination_group.create e members in
  let matrix = Termination_compare.build e captures group in
  let shapes = Termination_shape.create e group.functions matrix in
  let reduction = Termination_reduction.create e group matrix shapes in
  let calls = Termination_calls.create e group matrix shapes reduction in
  let start =
    Termination_branches.create e captures group matrix shapes reduction calls
  in
  let ( functions,
        component,
        restore,
        roots,
        confirmed,
        has_calls,
        parents,
        cutoff,
        cyclic ) =
    Termination_group.
      ( group.functions,
        group.component,
        group.restore,
        group.roots,
        group.confirmed,
        group.has_calls,
        group.parents,
        group.cutoff,
        group.cyclic )
  in
  let graph = matrix.Termination_compare.graph in
  let failing = ref None in
  (try
     List.iter
       (fun root ->
         if Hashtbl.mem cyclic root then (
           graph := Size_change.create ~cutoff ();
           List.iter
             (fun (id, _, _, tree) ->
               if Hashtbl.find_opt component id = Some root && has_calls tree
               then start id tree)
             functions;
           match Size_change.check !graph with
           | None -> Hashtbl.replace confirmed root ()
           | Some caller -> (
               match !failing with
               | Some other when other <= caller -> ()
               | _ -> failing := Some caller))
         else Hashtbl.replace confirmed root ())
       roots
   with error ->
     restore ();
     raise
       (match error with
       | Size_change.Resource_exhausted -> Core.Resource_exhausted Core.Steps
       | error -> error));
  restore ();
  match !failing with
  | None -> ()
  | Some caller ->
      (* Agda names the definition whose copatterns define the field. agx
         names it when the field belongs to an eta record. *)
      let rec named caller =
        match Hashtbl.find_opt parents caller with
        | Some (parent, _, _)
          when group_member parent functions
               && Session.Ids.mem e.session.copattern_fields parent ->
            named parent
        | _ -> caller
      in
      let caller = named caller in
      let token =
        match List.find_opt (fun (id, _, _, _) -> id = caller) functions with
        | Some (_, token, _, _) -> token
        | None -> 0
      in
      Session.fail e token
        (Printf.sprintf
           "termination checking failed for %s: a recursive call does not \
            decrease any argument"
           (Core.short_name (Core.global core caller).Core.name))
