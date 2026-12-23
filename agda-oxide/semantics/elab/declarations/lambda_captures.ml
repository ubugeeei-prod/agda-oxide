(* A pattern lambda takes every variable around it. Strengthen a checked,
   private helper over the captures used by its tree and type. Each retained
   binder also retains the captures in its domain. *)

(* The helper has to keep all of its captures. *)
exception Keep

type survey = {
  e : Session.state;
  helper : int;
  captures : int;
  used : bool array;
  mutable remaining : int;  (** how many more nodes to visit *)
}

let visit survey =
  if survey.remaining = 0 then raise Keep;
  survey.remaining <- survey.remaining - 1;
  Term.tick survey.e.core

(* Find the captures that are used. A term stands below [outer] captures and
   [inner] variables of its own. *)

let mark survey slot =
  if slot < 0 then raise Keep;
  if slot < survey.captures then survey.used.(slot) <- true

let mark_variable survey ~outer ~inner index =
  if index >= inner then mark survey (outer + inner - 1 - index)

let is_field_of_active_copattern survey id =
  let { e; _ } = survey in
  let is_id field =
    visit survey;
    field = id
  in
  List.exists
    (fun owner ->
      visit survey;
      match Session.Ids.find_opt e.session.copattern_fields owner with
      | Some (_, fields) -> Array.exists is_id fields
      | None -> false)
    e.active_copatterns

let rec inspect survey ~outer inner term =
  visit survey;
  match term with
  | Term.Var index -> mark_variable survey ~outer ~inner index
  | Term.Meta _ -> raise Keep
  (* Zonk can replace an inferred receiver with its eta constructor.
     Under a recursive copattern that exposes an unapplied auxiliary
     instead of the field call on its argument. Keep the original
     helper so termination can recover the instance search witness. *)
  | Term.Def id
    when id = survey.helper || is_field_of_active_copattern survey id ->
      raise Keep
  | Term.Def _ | Term.Con _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      ()
  | Term.Lam (_, body) -> inspect survey ~outer (inner + 1) body
  | Term.Pi (_, domain, body) ->
      inspect survey ~outer inner domain;
      inspect survey ~outer (inner + 1) body
  | Term.App (head, argument) ->
      inspect survey ~outer inner head;
      inspect survey ~outer inner argument
  | Term.Proj (value, _, _)
  | Term.Sort (Term.Universe value | Term.Proposition value | Term.Strict value)
    ->
      inspect survey ~outer inner value

let rec inspect_tree survey inner tree =
  let outer = survey.captures in
  visit survey;
  match tree with
  | Term.Unreachable -> ()
  (* The functions of the fields take every capture. *)
  | Term.Copattern _ -> raise Keep
  | Term.Body term -> inspect survey ~outer inner term
  | Term.Bind rest -> inspect_tree survey (inner + 1) rest
  | Term.Bound (term, rest) ->
      inspect survey ~outer inner term;
      inspect_tree survey (inner + 1) rest
  | Term.Split { slot; branches; index_refinements; _ } ->
      let inspect_refinement inner (index, term) =
        mark_variable survey ~outer ~inner index;
        inspect survey ~outer inner term
      in
      let inspect_branch ordinal branch =
        visit survey;
        match branch with
        | None -> ()
        | Some (fields, tree) ->
            let inner = inner + fields in
            Option.iter
              (fun refinements ->
                List.iter (inspect_refinement inner)
                  (Iarray.get refinements ordinal))
              index_refinements;
            inspect_tree survey inner tree
      in
      mark survey slot;
      Iarray.iteri inspect_branch branches
  | Term.Split_literal { slot; cases; fallback } ->
      mark survey slot;
      Iarray.iter (fun (_, branch) -> inspect_tree survey inner branch) cases;
      inspect_tree survey inner fallback

(* Take the captures off a type and its tree. The last one comes first. *)
let split_captures survey type_ tree =
  let rec split slot bindings type_ tree =
    if slot = survey.captures then (bindings, type_, tree)
    else (
      visit survey;
      match (type_, tree) with
      | Term.Pi (binder, domain, rest), Term.Bind body ->
          split (slot + 1) ((slot, binder, domain) :: bindings) rest body
      | _ -> raise Keep)
  in
  split 0 [] type_ tree

(* Rename terms to the captures that remain. *)

type renaming = {
  survey : survey;
  positions : int array;  (** of each used capture among those retained *)
  retained : int;
}

let renaming survey =
  let retained = ref 0 in
  let position used =
    let position = !retained in
    if used then incr retained;
    position
  in
  let positions = Array.map position survey.used in
  if !retained = survey.captures then raise Keep;
  { survey; positions; retained = !retained }

let capture_position { survey; positions; _ } slot =
  if not survey.used.(slot) then raise Keep;
  positions.(slot)

let rename_slot renaming slot =
  let { survey; retained; _ } = renaming in
  if slot < survey.captures then capture_position renaming slot
  else retained + (slot - survey.captures)

(* A variable below [outer] captures, of which [kept] remain. *)
let rename_variable renaming ~outer ~kept ~inner index =
  if index < inner then index
  else inner + kept - 1 - capture_position renaming (outer + inner - 1 - index)

let rec rename renaming ~outer ~kept inner term =
  visit renaming.survey;
  let same = rename renaming ~outer ~kept in
  match term with
  | Term.Var index ->
      Term.Var (rename_variable renaming ~outer ~kept ~inner index)
  | Term.Lam (binder, body) -> Term.Lam (binder, same (inner + 1) body)
  | Term.Pi (binder, domain, body) ->
      Term.Pi
        ( Term.map_binder_terms (same inner) binder,
          same inner domain,
          same (inner + 1) body )
  | Term.App (head, argument) -> Term.App (same inner head, same inner argument)
  | Term.Proj (value, field, projection) ->
      Term.Proj (same inner value, field, projection)
  | Term.Sort (Term.Universe level) ->
      Term.Sort (Term.Universe (same inner level))
  | Term.Sort (Term.Proposition level) ->
      Term.Sort (Term.Proposition (same inner level))
  | Term.Sort (Term.Strict level) -> Term.Sort (Term.Strict (same inner level))
  | ( Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) )
    as term ->
      term

let rename_type renaming bindings type_ =
  let { survey; positions; retained } = renaming in
  let bind body (slot, binder, domain) =
    if not survey.used.(slot) then body
    else
      let rename = rename renaming ~outer:slot ~kept:positions.(slot) 0 in
      Term.Pi (Term.map_binder_terms rename binder, rename domain, body)
  in
  List.fold_left bind
    (rename renaming ~outer:survey.captures ~kept:retained 0 type_)
    bindings

let rename_tree renaming tree =
  let { survey; retained; _ } = renaming in
  let outer = survey.captures and kept = retained in
  Lambda_trees.rename
    ~visit:(fun () -> visit survey)
    ~slot:(rename_slot renaming)
    ~offset:(rename_variable renaming ~outer ~kept)
    ~rename_clause:(rename renaming ~outer ~kept)
    0 tree

(* The helper applied to the captures that it still takes. *)
let apply_retained { helper; captures; used; _ } =
  let reference = ref (Term.Def helper) in
  Array.iteri
    (fun slot used ->
      if used then
        reference := Term.App (!reference, Term.Var (captures - 1 - slot)))
    used;
  !reference

(* Metavariables solved since the helper was checked take every capture as
   an argument; their solutions show which are used. *)
let zonk e ctx inner term =
  let env =
    List.init inner (fun index ->
        { Term.operand_raw = Term.VRigid (inner - 1 - index, []) })
  in
  Generalization.zonk e { ctx with Context.level = inner; Context.env } term

let strengthen survey ctx =
  let { e; captures; used; _ } = survey in
  let global = Term.global e.core survey.helper in
  match Lambda_trees.checked global with
  | None -> raise Keep
  | Some (fn, tree) ->
      let tree = Lambda_trees.map_terms (zonk e ctx) 0 tree in
      let bindings, type_, tree =
        split_captures survey (zonk e ctx 0 global.type_) tree
      in
      inspect survey ~outer:captures 0 type_;
      inspect_tree survey 0 tree;
      List.iter
        (fun (slot, _, domain) ->
          if used.(slot) then inspect survey ~outer:slot 0 domain)
        bindings;
      let renaming = renaming survey in
      let type_ = rename_type renaming bindings type_ in
      let tree =
        Definitions.wrap renaming.retained (rename_tree renaming tree)
      in
      let type_value = Eval.eval e.core [] type_ in
      global.type_ <- type_;
      global.type_value <- type_value;
      fn.Term.tree <- Some tree;
      apply_retained survey

(* Refer to the helper from the context that it was made in. *)
let reference (e : Session.state) (ctx : Session.ctx) helper =
  let captures = ctx.level in
  let remaining = min 4_096 (Term.remaining_steps e.core / 4) in
  let original () = fst (Heads.global_reference e ctx helper captures) in
  if
    captures = 0 || captures > remaining
    || Term.global_count e.core <> helper + 1
  then original ()
  else
    let used = Array.make captures false in
    try strengthen { e; helper; captures; used; remaining } ctx
    with Keep -> original ()
