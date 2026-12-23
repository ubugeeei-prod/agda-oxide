let is_builtin, size_index = Sizes_views.(is_builtin, size_index)

(* Polarities ([Agda.TypeChecking.Polarity]). Infer size parameters from
   occurrences in constructors and the first size index by [sizePolarity].
   The separate [field_polarities] view also recognizes nondependent,
   strictly positive type parameters. *)

let meet left right =
  match (left, right) with
  | Session.Nonvariant, p | p, Session.Nonvariant -> p
  | Session.Invariant, _ | _, Session.Invariant -> Session.Invariant
  | Session.Covariant, Session.Covariant -> Session.Covariant
  | Session.Contravariant, Session.Contravariant -> Session.Contravariant
  | _ -> Session.Invariant

let compose outer inner =
  match (outer, inner) with
  | Session.Nonvariant, _ | _, Session.Nonvariant -> Session.Nonvariant
  | Session.Invariant, _ | _, Session.Invariant -> Session.Invariant
  | Session.Covariant, p -> p
  | Session.Contravariant, Session.Covariant -> Session.Contravariant
  | Session.Contravariant, Session.Contravariant -> Session.Covariant

let flip = function
  | Session.Covariant -> Session.Contravariant
  | Session.Contravariant -> Session.Covariant
  | p -> p

(* The polarity of the variable with de Bruijn index [index] in [term], in a
   position of polarity [current]. [of_head] gives the polarities of a
   definition's arguments. *)
let rec occurrence ~of_head index current term =
  match term with
  | Term.Var found -> if found = index then current else Session.Nonvariant
  | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _ -> Session.Nonvariant
  | Term.Pi (_, domain, codomain) ->
      meet
        (occurrence ~of_head index (flip current) domain)
        (occurrence ~of_head (index + 1) current codomain)
  | Term.Lam (_, body) -> occurrence ~of_head (index + 1) current body
  | Term.App _ -> (
      let head, arguments = Term.spine_view [] term in
      let invariant argument =
        if Term.free_in index argument then Session.Invariant
        else Session.Nonvariant
      in
      match head with
      | Term.Var found ->
          List.fold_left
            (fun found argument -> meet found (invariant argument))
            (if found = index then current else Session.Nonvariant)
            arguments
      | Term.Def id ->
          let polarities = of_head id in
          List.fold_left meet Session.Nonvariant
            (List.mapi
               (fun position argument ->
                 let p =
                   if position < Array.length polarities then
                     polarities.(position)
                   else Session.Invariant
                 in
                 match p with
                 | Session.Invariant -> invariant argument
                 | p -> occurrence ~of_head index (compose current p) argument)
               arguments)
      | _ ->
          List.fold_left
            (fun found argument -> meet found (invariant argument))
            (invariant head) arguments)
  | Term.Proj (record, _, _) ->
      if Term.free_in index record then Session.Invariant
      else Session.Nonvariant
  | Term.Sort _ ->
      if Term.free_in index term then Session.Invariant else Session.Nonvariant

let rec telescope count term =
  match term with
  | Term.Pi (binder, domain, codomain) when count > 0 ->
      let rest, target = telescope (count - 1) codomain in
      ((binder, domain) :: rest, target)
  | _ -> ([], term)

let rec full_telescope term =
  match term with
  | Term.Pi (binder, domain, codomain) ->
      let rest, target = full_telescope codomain in
      ((binder, domain) :: rest, target)
  | _ -> ([], term)

(* Whether a type term is [Size] itself, or [Size< u]. *)
let is_size_term e = function
  | Term.Def id -> is_builtin e "SIZE" id
  | _ -> false

let is_size_lt_term e = function
  | Term.App (Term.Def id, _) -> is_builtin e "SIZELT" id
  | _ -> false

(* The variables of a type's telescope, for reading its polarities. *)
type telescope_view = {
  (* The domains of the parameters and indices, outermost first. *)
  arguments : (Term.binder * Term.term) list;
  count : int;
  target : Term.term;
}

(* Whether variable [k] of the type's telescope is used in a later part
   of the telescope whose own argument is used ([dependentPolarity],
   which ignores nonvariant arguments). *)
let used_later { arguments; count; target } polarities k =
  let rec go position = function
    | [] -> false
    | (_, domain) :: rest ->
        position > k
        && polarities.(position) <> Session.Nonvariant
        && Term.free_in (position - k - 1) domain
        || go (position + 1) rest
  in
  go 0 arguments || Term.free_in (count - 1 - k) target

(* The occurrences of parameter [k] in the fields of every constructor. *)
let parameter_polarity ~of_head ~parameters constructor_fields k =
  (* Parameter [k] is de Bruijn index [parameters - 1 - k] at the
     start of the fields, one more under each field. *)
  let add_field (index, found) (_, domain) =
    (index + 1, meet found (occurrence ~of_head index Session.Covariant domain))
  in
  Array.fold_left
    (fun found fields ->
      let _, polarity =
        List.fold_left add_field (parameters - 1 - k, Session.Nonvariant) fields
      in
      meet found polarity)
    Session.Nonvariant constructor_fields

let rec polarities e id =
  match Session.Ids.find_opt e.Session.session.polarities id with
  | Some known -> known
  | None -> (
      match Session.datatype_of e id with
      | Some info when info.Term.defined && Sizes_views.active e ->
          (* A type met again while its polarities are computed, through
             another type of its mutual block, counts as invariant. *)
          Session.Ids.replace e.session.polarities id [||];
          let computed = compute e id info in
          Session.Ids.replace e.session.polarities id computed;
          computed
      | _ -> [||])

and builtin_polarities e id =
  if is_builtin e "SIZELT" id || is_builtin e "SIZESUC" id then
    Some [| Session.Covariant |]
  else if is_builtin e "SIZEMAX" id then
    Some [| Session.Covariant; Session.Covariant |]
  else None

and compute e id (info : Term.datatype) =
  let core = e.Session.core in
  (* As in Agda's [dependentPolarity], instantiate solved metas before
     checking both the size domains and their uses in later binders.
     In [data D i], a constructor field can be what fixes [i : Size]. *)
  let arguments, target =
    full_telescope
      (Unify.instantiate_solved core 0 (Term.global core id).Term.type_)
  in
  let type_ = { arguments; count = List.length arguments; target } in
  let polarities = parameter_polarities e id info type_ in
  (match List.nth_opt arguments info.parameters with
  | Some (_, domain)
    when info.indices > 0 && (not info.record) && is_size_term e domain ->
      let candidate = Array.copy polarities in
      candidate.(info.parameters) <- Session.Covariant;
      if Array.for_all (size_constructor e id info candidate) info.constructors
      then polarities.(info.parameters) <- Session.Covariant
  | _ -> ());
  polarities

(* Assume the most permissive polarities for the type itself and refine
   until nothing changes, as the occurrence analysis reaches a fixed
   point. *)
and parameter_polarities e id (info : Term.datatype) type_ =
  let core = e.Session.core and parameters = info.parameters in
  let current = Array.make type_.count Session.Nonvariant in
  let of_head head =
    if head = id then current
    else
      match builtin_polarities e head with
      | Some known -> known
      | None -> polarities e head
  in
  (* A solved level argument can still syntactically mention every
     parameter. Inspect the instantiated fields once across iterations. *)
  let constructor_fields =
    lazy
      (Array.map
         (fun constructor ->
           let type_ = (Term.global core constructor).Term.type_ in
           let _, rest = telescope parameters type_ in
           fst (full_telescope (Unify.instantiate_solved core parameters rest)))
         info.constructors)
  in
  let refined k domain =
    if
      k >= parameters
      || (not (is_size_term e domain || is_size_lt_term e domain))
      || used_later type_ current k
    then Session.Invariant
    else
      parameter_polarity ~of_head ~parameters (Lazy.force constructor_fields) k
  in
  let rec iterate () =
    let next = Array.copy current in
    List.iteri
      (fun k (_, domain) -> next.(k) <- refined k domain)
      type_.arguments;
    if next <> current then (
      Array.blit next 0 current 0 type_.count;
      iterate ())
  in
  iterate ();
  current

(* A strictly positive parameter can carry a sized type through a field
   or an application of the type former. A dependent parameter still
   requires equality. Never change the cached comparison polarities. *)
and field_polarities e head =
  let known = polarities e head in
  let global = Term.global e.Session.core head in
  match
    (global.Term.definition, Session.Ids.find_opt e.session.occurrences head)
  with
  | Term.Datatype other, Some occurrences
    when (not global.sealed) && other.Term.defined && other.parameters > 0
         && Array.length known >= other.parameters ->
      let result = Array.copy known in
      let rec type_parameter = function
        | Term.Pi (_, _, body) -> type_parameter body
        | Term.Sort _ -> true
        | _ -> false
      in
      let rec visit position = function
        | Term.Pi (_, domain, rest) when position < other.parameters ->
            Term.tick e.core;
            if
              position < Array.length occurrences
              && (match occurrences.(position) with
                 | Session.Strict_pos | Session.Guard_pos -> true
                 | _ -> false)
              && type_parameter domain
              && not (Term.free_in 0 rest)
            then result.(position) <- Session.Covariant;
            visit (position + 1) rest
        | _ -> ()
      in
      visit 0 (Unify.instantiate_solved e.core 0 global.type_);
      result
  | _ -> known

(* [sizePolarity]: a constructor of a sized datatype takes a size [j] such
   that its target's size index is [j] plus successors, [j] occurs nowhere
   else in the target, and only covariantly in the later fields. *)
and size_constructor e id (info : Term.datatype) candidate constructor =
  let parameters = info.parameters in
  let _, rest =
    telescope parameters (Term.global e.Session.core constructor).Term.type_
  in
  let fields, target = full_telescope rest in
  let count = List.length fields in
  let of_head head =
    if head = id then candidate
    else
      match builtin_polarities e head with
      | Some known -> known
      | None -> field_polarities e head
  in
  let _, target_arguments = Term.spine_view [] target in
  let index_argument = List.nth_opt target_arguments parameters in
  let others =
    List.filteri (fun position _ -> position <> parameters) target_arguments
  in
  let is_only_index index =
    match Option.bind index_argument (size_index e) with
    | Some found when found = index ->
        not (List.exists (Term.free_in index) others)
    | _ -> false
  in
  let is_covariant later =
    let add_field (depth, ok) (_, domain) =
      let p = occurrence ~of_head depth Session.Covariant domain in
      (depth + 1, ok && (p = Session.Nonvariant || p = Session.Covariant))
    in
    snd (List.fold_left add_field (0, true) later)
  in
  let rec check position = function
    | [] -> false
    | (_, domain) :: later ->
        (* The field is de Bruijn index [count - 1 - position] in the
           target. *)
        is_size_term e domain
        && is_only_index (count - 1 - position)
        && is_covariant later
        || check (position + 1) later
  in
  check 0 fields
