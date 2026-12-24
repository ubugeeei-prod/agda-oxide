(* Which parameters of a datatype its constructors never mention.

   Upstream's [computeOccurrences] counts an argument of a datatype as used
   when a constructor's fields or the indices of its target mention that
   parameter. A function that only passes its own argument on to such an
   unused parameter does not use the argument either. Comparing two
   applications of the datatype itself still compares every parameter, as
   upstream does without phantom types. *)

let max_parameters = Sys.int_size - 1

(* Datatypes in fields of datatypes, before every parameter counts. *)
let max_nesting = 16
let slots = 64
let first_parameters count = (1 lsl count) - 1

(* One question reads each datatype at most once. While it reads one, a
   reference back to it from a mutual block uses every parameter. *)
type query = { mutable known : (int * int) list; mutable nesting : int }

(* A completed datatype never changes. The other members of a mutual block
   can still receive constructors. *)
let completed st id =
  if id < 0 || id >= st.Term.scope.completed_globals then Null
  else
    match Term.global st id with
    | { Term.sealed = false; definition = Term.Datatype info; _ }
      when info.defined && info.parameters > 0
           && info.parameters <= max_parameters
           && Term.rewrite_rules_for st id = [] ->
        This info
    | _ -> Null

let recorded st id info =
  let table = st.Term.scope.family_parameters in
  if Array.length table = 0 then None
  else
    match table.(id land (slots - 1)) with
    | Some (owner, source, mask) when owner = id && source == info ->
        Term.tick st;
        Some mask
    | _ -> None

let rec unused st id =
  match completed st id with
  | Null -> 0
  | This info -> (
      let scope = st.Term.scope in
      match recorded st id info with
      | Some mask -> mask
      | None ->
          let mask = scan st { known = []; nesting = 0 } id info in
          if Array.length scope.family_parameters = 0 then
            scope.family_parameters <- Array.make slots None;
          scope.family_parameters.(id land (slots - 1)) <- Some (id, info, mask);
          mask)

(* The parameters that a field's datatype [id] ignores. *)
and nested st query id =
  match List.assoc_opt id query.known with
  | Some mask ->
      Term.tick st;
      mask
  | None -> (
      match completed st id with
      | Null -> 0
      | This info -> (
          match recorded st id info with
          | Some mask -> mask
          | None when query.nesting >= max_nesting -> 0
          | None -> scan st query id info))

and scan st query id info =
  query.known <- (id, 0) :: query.known;
  query.nesting <- query.nesting + 1;
  let all = first_parameters info.Term.parameters in
  let used =
    Array.fold_left
      (fun used constructor ->
        if used land all = all then used
        else
          let type_ = (Term.global st constructor).Term.type_ in
          constructor_uses st query id info.Term.parameters used type_)
      0 info.Term.constructors
  in
  let mask = all land lnot used in
  query.nesting <- query.nesting - 1;
  query.known <- (id, mask) :: query.known;
  mask

(* The parameters come first in the type of a constructor. Their own types
   do not count, as upstream collects no occurrences from them. *)
and constructor_uses st query id parameters used type_ =
  let rec fields count type_ =
    match type_ with
    | Term.Pi (_, _, body) when count > 0 -> fields (count - 1) body
    | _ when count > 0 -> -1
    | _ -> mentions st query id parameters 0 used type_
  in
  fields parameters type_

(* [used] with the parameters that [term] uses under [depth] binders. *)
and mentions st query id parameters depth used term =
  let go = mentions st query id parameters in
  Term.tick st;
  match term with
  | Term.Var index ->
      let position = parameters - 1 - (index - depth) in
      if index >= depth && position >= 0 then used lor (1 lsl position)
      else used
  | Term.Def _ | Term.Con _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      used
  | Term.Lam (_, body) -> go (depth + 1) used body
  | Term.Pi (binder, domain, body) ->
      let found = ref used in
      ignore
        (Term.binder_uses
           (fun term ->
             found := go depth !found term;
             false)
           binder);
      go (depth + 1) (go depth !found domain) body
  | Term.Proj (term, _, _)
  | Term.Sort (Term.Universe term | Term.Proposition term | Term.Strict term) ->
      go depth used term
  | Term.Meta _ | Term.App _ -> (
      match Term.spine_view [] term with
      | Term.Meta meta, _ when Term.meta_solved st meta ->
          go depth used
            (Unify_bodies.read_solution ~polarity:false st (parameters + depth)
               term)
      | Term.Meta _, _ -> -1
      | Term.Def callee, arguments ->
          let own = callee = id in
          let skipped = if own then 0 else nested st query callee in
          operands st query id parameters depth used ~own skipped 0 arguments
      | head, arguments ->
          List.fold_left (go depth) (go depth used head) arguments)

(* A field of the datatype itself passes a parameter on in its own position,
   which is not a use. *)
and operands st query id parameters depth used ~own skipped position = function
  | [] -> used
  | argument :: rest ->
      let passed_on =
        match argument with
        | Term.Var index ->
            own && position < parameters
            && index - depth = parameters - 1 - position
        | _ -> false
      in
      let used =
        if passed_on || skipped land 1 <> 0 then used
        else mentions st query id parameters depth used argument
      in
      operands st query id parameters depth used ~own (skipped lsr 1)
        (position + 1) rest
