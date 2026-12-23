let inline_body, inlinable = Termination_inline.(inline_body, inlinable)
let shift, substitute, occurs = Termination_inline.(shift, substitute, occurs)

let mentioned_members, clause_members =
  Termination_members.(mentioned_members, clause_members)

module Branches = Termination_branches
module Calls = Termination_calls
module Matrix = Termination_matrix
module Group = Termination_group
module Reduction = Termination_reduction
module Shape = Termination_shape
module SizeChange = Size_change

(* Whether every cycle of calls in the graph descends, or else the caller to
   blame. A ring of functions has a closure that is cubic in its length, and
   one argument that descends all around proves it in linear time. Closing a
   handful of calls is cheaper than looking for that argument. *)
let undecreasing_caller core graph =
  if
    SizeChange.edges graph >= 16
    && SizeChange.strict_cycles ~first:1 ~spend:(Term.charge core) graph
  then None
  else SizeChange.check graph

(* Check the strongly connected component of [root]. *)
let check_component (group : Group.t) (matrix : Matrix.t) branches core root =
  matrix.graph := SizeChange.create ~cutoff:group.cutoff ();
  List.iter
    (fun (id, _, _, tree) ->
      if
        Hashtbl.find_opt group.components.component id = Some root
        && Group.has_calls group tree
      then Branches.inspect_clauses branches id tree)
    group.functions;
  undecreasing_caller core !(matrix.graph)

(* Check the components in order. Answers the first caller, by its number,
   that does not descend. *)
let check_components (group : Group.t) check =
  List.fold_left
    (fun failing root ->
      let outcome =
        if Hashtbl.mem group.components.cyclic root then check root else None
      in
      match (outcome, failing) with
      | None, _ ->
          Hashtbl.replace group.confirmed root ();
          failing
      | Some caller, Some other when other <= caller -> failing
      | Some _, _ -> outcome)
    None group.components.roots

(* Agda names the definition whose copatterns define the field. agx names it
   when the field belongs to an eta record. *)
let rec reported_caller (e : Session.state) (group : Group.t) caller =
  match Hashtbl.find_opt group.parents caller with
  | Some { definition; _ }
    when Termination_terms.group_member definition group.functions
         && Session.Ids.mem e.session.copattern_fields definition ->
      reported_caller e group definition
  | _ -> caller

let refuse (e : Session.state) (group : Group.t) caller =
  let caller = reported_caller e group caller in
  let token =
    match List.find_opt (fun (id, _, _, _) -> id = caller) group.functions with
    | Some (_, token, _, _) -> token
    | None -> 0
  in
  Session.fail e token
    (Printf.sprintf
       "termination checking failed for %s: a recursive call does not decrease \
        any argument"
       (Term.short_name (Term.global e.core caller).Term.name))

(* Check each strongly connected component with its shared size-change
   budget, restoring the original definitions even on a failed check. *)
let check_group captures (e : Session.state) members =
  let group = Group.create e members in
  let matrix = Matrix.create e captures group in
  let shapes = Shape.create e group matrix in
  let reduction = Reduction.create e group matrix shapes in
  let calls = Calls.create ~captures e group matrix shapes reduction in
  let branches =
    Branches.create e captures group matrix shapes reduction calls
  in
  let failing =
    try check_components group (check_component group matrix branches e.core)
    with error ->
      Group.restore group.functions;
      raise
        (match error with
        | SizeChange.Resource_exhausted -> Term.Resource_exhausted Term.Steps
        | error -> error)
  in
  Group.restore group.functions;
  Option.iter (refuse e group) failing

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
