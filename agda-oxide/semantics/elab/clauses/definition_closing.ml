let is_non_terminating (e : Session.state) id =
  match Session.Ids.find_opt e.session.seals id with
  | Some { Session.owner = Session.Non_terminating; _ } -> true
  | _ -> false

(* Finish the metavariables that waited for the bodies of [group]. All pending
   splits are now available. Discharge the saved body ranges
   before termination analysis inspects the instantiated clauses. *)
let finish_deferred (e : Session.state) group =
  let is_due (id, _, _) =
    id >= 0
    && List.exists
         (fun (other, _) ->
           Term.tick e.core;
           id = other)
         group
  in
  match List.partition is_due e.deferred with
  | [], _ -> ()
  | due, others ->
      e.deferred <- others;
      Metas.finish_declaration e (Term.meta_count e.core)
        ~also:(List.map (fun (_, first, limit) -> (first, limit)) due)

let finish_mutual (e : Session.state) =
  match e.cumulative_mutual with
  | None -> ()
  | Some mark as mutual ->
      e.cumulative_mutual <- None;
      Fun.protect
        ~finally:(fun () -> e.cumulative_mutual <- mutual)
        (fun () -> Metas.finish_declaration e mark)

(* Definitions from a NON_TERMINATING signature stay sealed. Reject mixed
   groups before disclosing any tree, including generated local helpers. *)
let refuse_mixed_group e = function
  | (first, _) :: (_ :: _ as rest) ->
      let expected = is_non_terminating e first in
      List.iter
        (fun (id, token) ->
          if is_non_terminating e id <> expected then
            Session.unsupported e token "NON_TERMINATING in a mutual group")
        rest
  | _ -> ()

(* Show the bodies of the abstract and opaque definitions of the group, which
   termination sees through. *)
let disclose_group (e : Session.state) group =
  let disclose (id, _) =
    match Session.Ids.find_opt e.session.seals id with
    | Some { Session.owner = Session.Non_terminating; _ } -> None
    | Some seal when (Term.global e.core id).Term.sealed ->
        Session.disclose e id seal;
        Some id
    | _ -> None
  in
  let disclosed = List.filter_map disclose group in
  e.session.shown <- disclosed @ e.session.shown

(* Agda's [termMutual] does nothing under --no-termination-check. *)
let check_termination (e : Session.state) group captures =
  if Options.termination_check e.options then (
    let is_assumed (id, _) = Session.Ids.mem e.session.assumed_terminating id in
    Fun.protect
      ~finally:(fun () -> Session.conceal e)
      (fun () ->
        if not (e.session.terminating_scope || List.exists is_assumed group)
        then Termination.check ~captures e group);
    (* Under --safe a closed proof has a canonical form: nothing can
       postulate it or reach it through a non-positive type. *)
    if Options.safe e.options then
      List.iter (fun (id, _) -> Eval.record_checked e.core id) group)
  else Session.conceal e

(* Agda's [checkProjectionLikeness_] examines only a completed
   singleton group. The kernel can then inspect its checked clauses. *)
let consider_projection_like (e : Session.state) = function
  | [ (id, _) ]
    when Options.projection_like e.options
         && (not
               (Session.Ids.mem e.session.seals id
               || Session.Ids.mem e.session.irrelevant id
               || Session.Ids.mem e.session.not_projection_like id))
         && (not (Eval.returns_recursive_field e.core id))
         && (Options.termination_check e.options
            || not (Termination.consumes_recursive_field e.core id)) ->
      (Term.global e.core id).Term.projection_status <-
        Term.Projection_candidate
  | _ -> ()

(* Observe coinductive clauses only after checking all recursive
   calls, including calls through an enclosing where block. *)
let check_coinductive_faces (e : Session.state) =
  let faces = List.rev e.coinductive_faces in
  e.coinductive_faces <- [];
  let mark = Term.meta_count e.core in
  List.iter (fun (head, face) -> Copatterns.check_boundary e head face) faces;
  Metas.finish_declaration e mark

(* Check the definitions of the open group together, once none of them waits
   for its clauses. *)
let end_group (e : Session.state) =
  if e.pending = [] && e.nesting = 0 && e.group <> [] then (
    if e.deferred <> [] then finish_deferred e e.group;
    finish_mutual e;
    let group = e.group in
    e.group <- [];
    let captures = e.termination_captures in
    e.termination_captures <- [];
    refuse_mixed_group e group;
    disclose_group e group;
    check_termination e group captures;
    consider_projection_like e group);
  Positivity.close e;
  if
    e.group = [] && e.pending = [] && e.nesting = 0 && e.coinductive_faces <> []
  then check_coinductive_faces e;
  Metas.remember_completed_group e
