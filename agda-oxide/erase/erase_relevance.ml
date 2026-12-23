module Context = Erase_context

let refuse, name, definition = Context.(refuse, name, definition)
let short_name, datatype_info = Context.(short_name, datatype_info)

let natural_datatype, boolean_datatype, uninspected =
  Context.(natural_datatype, boolean_datatype, uninspected)

(* {1 The shapes of types} *)

let rec ends_in_prop = function
  | Term.Sort (Term.Proposition _ | Term.Proposition_omega _) -> true
  | Term.Pi (_, _, codomain) -> ends_in_prop codomain
  | _ -> false

let rec ends_in_sort = function
  | Term.Sort _ -> true
  | Term.Pi (_, _, codomain) -> ends_in_sort codomain
  | _ -> false

(* A domain whose inhabitants are types or levels. *)
let type_domain = function
  | Term.Def id when id = Term.level_type -> true
  | domain -> ends_in_sort domain

let rec drop_binders count = function
  | Term.Pi (_, _, codomain) when count > 0 -> drop_binders (count - 1) codomain
  | type_ -> type_

let rec type_head = function
  | Term.App (fn, _) -> type_head fn
  | Term.Def id -> Some id
  | _ -> None

let rec pi_count = function
  | Term.Pi (_, _, codomain) -> 1 + pi_count codomain
  | _ -> 0

(* {1 Types without run-time values} *)

(* A domain the elaborator left as a solved metavariable, such as the type
   of a generalized variable, by its solution. Only the shape matters here, so
   an applied solution's lambdas are dropped without substituting. *)
let rec solved (ctx : Context.context) term =
  match term with
  | Term.Meta meta -> (
      match Check.Hir.meta_term ctx.checked meta with
      | Some solution -> solved ctx solution
      | None -> term)
  | Term.App (fn, _) -> (
      match solved ctx fn with
      | Term.Lam (_, body) -> solved ctx body
      | _ -> term)
  | _ -> term

(* A type whose values carry no information: a datatype or record with at
   most one constructor whose fields are all erasable, such as [_≡_], [⊤]
   and [⊥], or a function type into one, such as [¬ A]. A value of such a
   type can only be matched by its single constructor or refuted, so it is
   never computed. A datatype met again while deciding is assumed erasable:
   a single-constructor type built only from itself, such as [Acc], carries
   no information either. *)
let rec proof_type (ctx : Context.context) type_ =
  match type_ with
  | Term.Pi (_, _, codomain) -> proof_type ctx codomain
  | _ -> (
      match type_head type_ with
      | None -> false
      | Some id -> (
          match Hashtbl.find_opt ctx.proofs id with
          | Some known -> known
          | None ->
              Hashtbl.replace ctx.proofs id true;
              let known = proof_datatype ctx id in
              Hashtbl.replace ctx.proofs id known;
              known))

and proof_datatype (ctx : Context.context) id =
  (not (natural_datatype ctx id || boolean_datatype ctx id))
  && (uninspected ctx id
     ||
     match Check.Hir.compiled_definition ctx.checked id with
     (* A datatype in Prop: its values are definitionally irrelevant. *)
     | type_, Term.Datatype _ when ends_in_prop type_ -> true
     | _, Term.Datatype info when info.defined -> (
         match info.constructors with
         | [||] -> true
         | [| constructor |] -> erasable_fields ctx info constructor
         | _ -> false)
     (* A type defined by a function, such as [¬ A = A → ⊥], is a proof
        type when every clause gives one. *)
     | type_, Term.Function { tree = Some tree; _ } when ends_in_sort type_ ->
         proof_leaves ctx tree
     | _ -> false)

and proof_leaves (ctx : Context.context) = function
  | Term.Body body -> proof_type ctx body
  | Term.Bind rest | Term.Bound (_, rest) -> proof_leaves ctx rest
  | Term.Split { branches; _ } ->
      Iarray.for_all
        (function
          | None -> true | Some (_, subtree) -> proof_leaves ctx subtree)
        branches
  | Term.Split_literal { cases; fallback; _ } ->
      proof_leaves ctx fallback
      && Iarray.for_all (fun (_, subtree) -> proof_leaves ctx subtree) cases
  | Term.Unreachable -> true
  | Term.Copattern _ -> false

(* Whether every field of the only constructor of [info] is erasable. *)
and erasable_fields (ctx : Context.context) (info : Term.datatype) constructor =
  match Check.Hir.compiled_definition ctx.checked constructor with
  | type_, Term.Constructor { fields; parameters; _ } ->
      let rec from index type_ =
        index >= fields
        ||
        match type_ with
        | Term.Pi (binder, domain, codomain) ->
            let irrelevant =
              index < Array.length info.irrelevant && info.irrelevant.(index)
            in
            (irrelevant || erasable ctx binder domain)
            && from (index + 1) codomain
        | _ -> false
      in
      from 0 (drop_binders parameters type_)
  | _ -> false

and erasable ctx (binder : Term.binder) domain =
  let domain = solved ctx domain in
  binder.erased || binder.irrelevant || type_domain domain
  || proof_type ctx domain

(* {1 Retained arguments and fields} *)

(* Erasure of the first [count] binders of a type telescope. Binders that the
   telescope does not show syntactically are kept. *)
let telescope_mask ctx count type_ =
  let mask = Array.make count false in
  let rec walk index = function
    | Term.Pi (binder, domain, codomain) when index < count ->
        mask.(index) <- erasable ctx binder domain;
        walk (index + 1) codomain
    | _ -> ()
  in
  walk 0 type_;
  mask

let retained_count mask =
  Array.fold_left (fun n erased -> if erased then n else n + 1) 0 mask

(* The property names of a record's retained fields, by field ordinal. *)
let record_fields ctx data =
  let info = datatype_info ctx data in
  let constructor =
    if Array.length info.constructors = 1 then info.constructors.(0)
    else refuse ("record " ^ name ctx data ^ " has no constructor")
  in
  let type_, fields =
    match definition ctx constructor with
    | type_, Term.Constructor c -> (drop_binders c.parameters type_, c.fields)
    | _ -> refuse "record constructor"
  in
  let mask = telescope_mask ctx fields type_ in
  Array.init fields (fun field ->
      let irrelevant =
        field < Array.length info.irrelevant && info.irrelevant.(field)
      in
      if mask.(field) || irrelevant || field >= Array.length info.projections
      then None
      else Some (short_name (name ctx info.projections.(field))))

let retained names =
  Array.of_list (List.filter_map Fun.id (Array.to_list names))
