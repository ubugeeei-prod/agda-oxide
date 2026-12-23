module Body = Definition_body

type clause = int * Parse.clause * Patterns.lhs

let rec splits_a_value (e : Session.state) = function
  | Session.P_con ([ id ], children, _) ->
      Term.tick e.core;
      (not (Term.eta_record e.core (Session.constructor_of e id).Term.datatype))
      || List.exists
           (fun (child : Session.arg_pattern) -> splits_a_value e child.pattern)
           children
  | _ -> false

let may_split = function
  | Mixfix.Leaf { Parse.form = Paren _ | Braces _ | Double_braces _; _ } -> true
  | _ -> false

let result_type (e : Session.state) (ctx : Session.ctx) id =
  let target = ref (Term.global e.core id).Term.type_value in
  for slot = 0 to ctx.level - 1 do
    target :=
      Session.instantiate_pi e !target (Context.slot_value e.core ctx slot)
  done;
  !target

(* A result family stuck on a neutral argument can expose its record only
   after a constructor split. Require a written split so checking the
   resulting projection lambda cannot repeat the same problem. *)
let splits_before_projection (e : Session.state) ctx id (mine : clause list) =
  let is_candidate = function
    | [ Mixfix.Leaf { Parse.form = Ident; _ } ] ->
        Copatterns.nested_branches mine
    | arguments -> List.exists may_split arguments
  in
  let is_split argument =
    may_split argument
    && splits_a_value e
         (Patterns.argument_pattern e ctx argument).Session.pattern
  in
  match mine with
  | (_, _, Patterns.Lhs_field (Patterns.Lhs_name (_, _, arguments), _, _, _))
    :: _
  | ( _,
      _,
      Patterns.Lhs_field
        ( Patterns.Lhs_field (Patterns.Lhs_name (_, _, arguments), _, _, []),
          _,
          _,
          [] ) )
    :: _
    when is_candidate arguments -> (
      match Copatterns.open_result e ctx (result_type e ctx id) with
      | _, Term.VDef (data, _) -> Copatterns.branch_fields e ctx data mine
      | _, Term.VBlocked (family, _ :: _, blocker)
        when blocker = Term.rigid && family >= 0 -> (
          match Term.global e.core family with
          | { Term.definition = Term.Function _; sealed = false; _ } ->
              List.exists is_split arguments
          | _ -> false)
      | _ -> false)
  | _ -> false

let trailing (e : Session.state) =
  if e.shadowing then Session.Let_binding else Session.As_written

(* Define a function by one case tree over all its clauses. *)
let define_whole ~let_clause ~allow_named ~defer_metas ?field_modules
    (e : Session.state) ctx id name head mine =
  if not e.shadowing then Body.remember_captures e id ctx;
  let nodes = Patterns.build_nodes ~allow_named e ctx name mine None in
  let nodes =
    if let_clause then
      List.map
        (fun (node : Session.node) ->
          let patterns =
            List.map (Patterns.let_argument ~signed:true e) node.patterns
          in
          { node with patterns })
        nodes
    else nodes
  in
  Body.define_function ?field_modules ~defer_metas ~trailing:(trailing e) e ctx
    id head nodes

(* Helpers are allocated in telescope order. A reordered or interleaved field
   must still discharge its constraints while the later clauses of its
   dependencies are hidden. *)
let rec in_field_order (parts : Copatterns.part list) =
  match parts with
  | earlier :: (later :: _ as rest) ->
      earlier.auxiliary < later.auxiliary
      && earlier.last < later.first && in_field_order rest
  | _ -> true

let has_named_where (mine : clause list) =
  List.exists
    (fun (_, (clause : Parse.clause), _) ->
      match clause.where_ with Some (Parse.Named_where _) -> true | _ -> false)
    mine

let install_field_modules e id modules =
  let public = Clauses.public_owner e id in
  List.iter
    (fun (token, name, contents, _) ->
      Imports.install_where e token name contents
        ~public:(public || Option.is_none name))
    (List.stable_sort
       (fun (a, _, _, _) (b, _, _, _) -> Int.compare a b)
       modules)

(* Check the values that the fields give at each face of a path, or keep the
   check for later when the record is coinductive. *)
let check_boundaries (e : Session.state) head ~by_clause boundaries =
  List.iter
    (fun (face : Session.Record_boundary.t) ->
      let face = { face with by_clause } in
      if Session.Ids.mem e.session.coinductive face.record then
        e.coinductive_faces <- (head, face) :: e.coinductive_faces
      else Copatterns.check_boundary e head face)
    boundaries

(* Require the metavariables of the fields that they left for the whole
   definition, and those made since [mark]. *)
let finish_fields (e : Session.state) id mark ~defer_metas =
  let own, others =
    List.partition (fun (other, _, _) -> other = id) e.deferred
  in
  e.deferred <- others;
  Metas.finish_declaration
    ?defer:(Body.declaration_deferral e ~defer_metas)
    e mark
    ~also:(List.map (fun (_, first, limit) -> (first, limit)) own)

(* Define a function from its clauses. Clauses that project the result define
   it field by field, each field as a function of its own. *)
let rec define_group ?(let_clause = false) ?(allow_named = true)
    ?(defer_metas = false) ?(path_field = false) ?field_modules
    (e : Session.state) ctx id name head (mine : clause list) =
  let is_whole (_, _, lhs) =
    match lhs with Patterns.Lhs_name _ -> true | _ -> false
  in
  let define_whole =
    define_whole ~let_clause ~allow_named ~defer_metas ?field_modules e ctx id
      name head
  in
  if not (List.exists Copatterns.projected mine) then define_whole mine
  else if List.exists is_whole mine || splits_before_projection e ctx id mine
  then define_whole (Copatterns.mixed_branches e ctx mine)
  else
    define_fields ~allow_named ~defer_metas ~path_field ?field_modules e ctx id
      name head mine

and define_fields ~allow_named ~defer_metas ~path_field ?field_modules
    (e : Session.state) ctx id name head mine =
  let mark = Term.meta_count e.core in
  let { Copatterns.missing; boundaries; parts } =
    Copatterns.plan ~path_field e ctx id name head mine
  in
  (* A later field can determine an implicit argument of an earlier field, as
     when an identity law fixes the arguments of composition. Check every
     helper now and require all its metas at the enclosing declaration's
     mark, after all fields and any path faces. *)
  let defer = boundaries <> [] || in_field_order parts in
  (* Field helpers group clauses out of source order. Share the pending
     modules across helpers so [Clauses.finish_in_scope] still checks source
     tokens before admitting a sibling. *)
  let own_modules =
    if Option.is_none field_modules && allow_named && has_named_where mine then
      Some (ref [])
    else None
  in
  let field_modules =
    if Option.is_some own_modules then own_modules else field_modules
  in
  let by_clause = ref [] in
  Copatterns.define e id parts (fun (part : Copatterns.part) ->
      match boundaries with
      | [ face ]
        when face.later = 0 && (not part.irrelevant)
             && not (List.exists Copatterns.projected part.clauses) ->
          let nodes =
            Patterns.build_nodes ~allow_named e ctx part.name part.clauses None
          in
          let faces =
            Copatterns.clause_boundaries e ~outer:ctx.Context.level face part
              nodes
          in
          Body.define_function ?field_modules ~defer_metas:defer
            ~boundaries:faces ~trailing:(trailing e) e ctx part.auxiliary
            part.token nodes;
          if faces <> [] then by_clause := part.auxiliary :: !by_clause
      | _ ->
          define_group ?field_modules ~allow_named ~defer_metas:defer
            ~path_field:(path_field || boundaries <> [])
            e ctx part.auxiliary part.name part.token part.clauses);
  Copatterns.refute_missing e head missing;
  check_boundaries e head ~by_clause:!by_clause boundaries;
  finish_fields e id mark ~defer_metas;
  Option.iter (fun modules -> install_field_modules e id !modules) own_modules;
  e.pending <- List.filter (fun (other, _) -> other <> id) e.pending;
  e.group <- (id, head) :: e.group;
  Body.end_group e
