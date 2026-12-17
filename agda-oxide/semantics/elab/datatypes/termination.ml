let inline_body, inlinable = Termination_inline.(inline_body, inlinable)
let shift, substitute, occurs = Termination_inline.(shift, substitute, occurs)

let mentioned_members, clause_members =
  Termination_terms.(mentioned_members, clause_members)

(* Check each strongly connected component with its shared size-change
   budget, restoring the original definitions even on a failed check. *)
let check_group captures (e : Session.state) members =
  let module SizeChange = Size_change in
  let core = e.core in
  let group_member = Termination_terms.group_member in
  let group = Termination_group.create e members in
  let matrix = Termination_compare.build e captures group in
  let shapes = Termination_shape.create e group matrix in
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
  let graph = matrix.graph in
  let failing = ref None in
  (try
     List.iter
       (fun root ->
         if Hashtbl.mem cyclic root then (
           graph := SizeChange.create ~cutoff ();
           List.iter
             (fun (id, _, _, tree) ->
               if Hashtbl.find_opt component id = Some root && has_calls tree
               then start id tree)
             functions;
           match SizeChange.check !graph with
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
       | SizeChange.Resource_exhausted -> Term.Resource_exhausted Term.Steps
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
           (Term.short_name (Term.global core caller).Term.name))

(* Calls and patterns are compared by their reduced shapes, so evaluation
   during the check need not retain the calls it unfolds. *)
let check ?(captures = []) (e : Session.state) members =
  let core = e.core in
  let retain = core.Term.retain_calls in
  core.retain_calls <- false;
  Fun.protect
    ~finally:(fun () -> core.retain_calls <- retain)
    (fun () -> check_group captures e members)

(* A self call in a constructor argument rules out projection likeness.
   Look only at plain clauses consuming constructed data. Leave direct
   loops and clauses that split on their arguments on the eager path. *)
let consumes_recursive_field core id =
  let rec argument matches = function
    | Term.App (fn, arg) ->
        Term.tick core;
        matches arg || argument matches fn
    | _ -> false
  in
  let self term =
    match Unify.application_head term with
    | Term.Def head -> head = id
    | _ -> false
  in
  let constructed term =
    match Unify.application_head term with
    | Term.Con _ -> argument self term
    | _ -> false
  in
  let rec plain = function
    | Term.Bind tree -> plain tree
    | Term.Body body -> (
        match Unify.application_head body with
        | Term.Def head when head <> id -> argument constructed body
        | _ -> false)
    | _ -> false
  in
  match (Term.global core id).Term.definition with
  | Term.Function { Term.tree = Some tree; _ } -> plain tree
  | _ -> false

(* A constant defined as a constructor of itself cannot project an
   argument. Keep the recursive tail available as a deferred call. *)
let returns_recursive_field core id =
  match (Term.global core id).Term.definition with
  | Term.Function
      { tree = Some (Term.Body (Term.App (Term.Con _, Term.Def tail))); _ } ->
      tail = id
  | _ -> false
