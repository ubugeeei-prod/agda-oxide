open Term
open Eval

(* Renamings map variables to positions; compare their keys as integers. *)
let[@zero_alloc strict] rec position key (map : (int * int) list @ local) =
  match map with
  | [] -> Null
  | (other, found) :: rest ->
      if Int.equal other key then This found else position key rest

let[@zero_alloc strict] mapped key (map @ local) =
  match position key map with Null -> false | This _ -> true

(* The arguments of a pattern are distinct variables. A projection of a
   variable counts as a variable of its own, [fst p] and [snd p] being as
   good as two variables, provided [p] itself is not also an argument. So
   does a projection of such a projection, [snd (fst p)], provided neither
   [p] nor [fst p] is an argument too. Such an argument is kept in the map
   under a negative key: the variable times [base] plus a code below [base].
   A field [f] has the code [f], and the field [g] of the field [f] has the
   code [field_limit + f * field_limit + g]. *)
let field_limit = 4096
let base = field_limit * (field_limit + 1)
let projected_key variable field = -(1 + field + (base * variable))

let nested_key variable inner outer =
  -(1 + field_limit + (inner * field_limit) + outer + (base * variable))

let[@zero_alloc strict] rec projected variable (map : (int * int) list @ local)
    =
  match map with
  | [] -> false
  | (key, _) :: rest ->
      (key < 0 && (-key - 1) / base = variable) || projected variable rest

(* Whether a projection of the field [inner] of [variable] is an argument. *)
let[@zero_alloc strict] rec nested_under variable inner
    (map : (int * int) list @ local) =
  match map with
  | [] -> false
  | (key, _) :: rest ->
      (key < 0
      && (-key - 1) / base = variable
      &&
      let code = (-key - 1) mod base in
      code >= field_limit && (code - field_limit) / field_limit = inner)
      || nested_under variable inner rest

let repeated = -1

(* An argument that is a constructor of a record with eta and relevant
   fields, such as [?f (x , y)], stands for its fields: Agda's [inverseSubst] maps each
   field's variable to the projection of the solution's parameter. Such a
   variable is kept at a position below [repeated] that codes the
   parameter's position and the field, and the parameter's own key, below
   every other key but those of frozen metavariables, holds the
   constructor. *)
let field_position position field = -(3 + (position * field_limit) + field)
let record_key position = (min_int / 2) + position

(* The key under which a frozen metavariable that is an argument is kept:
   below every key of a variable or of a projection. *)
let frozen_key meta = min_int + meta

(* Fresh metavariables usually receive the entire context, newest first. That
   substitution is the identity: neither a position list nor a search is needed.
   Recognize only raw variables; every other spine keeps the general path. *)
let[@zero_alloc strict] rec full_context size = function
  | [] -> size = 0
  | EApp (VRigid (variable, [])) :: rest when size > 0 && variable = size - 1 ->
      full_context (size - 1) rest
  | _ -> false

(* The positions of the arguments of a metavariable, when they make a
   pattern: how many there are, and the key of each with its position. *)
let rec invert_spine st spine = exclave_
  match spine with
  | [] -> Some (0, [])
  | EApp argument :: rest -> (
      match invert_spine st rest with
      | None -> None
      | Some (domain, map) -> (
          match force st argument with
          | VRigid (variable, [])
            when (not (mapped variable map)) && not (projected variable map) ->
              Some (domain + 1, (variable, domain) :: map)
          | VFlex (frozen, _)
            when st.metas.(frozen).frozen
                 && not (mapped (frozen_key frozen) map) ->
              (* A frozen metavariable is a fixed unknown: as an argument it
                 is as good as a variable. *)
              Some (domain + 1, (frozen_key frozen, domain) :: map)
          | VRigid (variable, []) when not (projected variable map) ->
              (* The same variable again. Which of its positions a solution
                 would mean cannot be told, so it may not mention the
                 variable at all; then the positions do not matter. *)
              Some (domain + 1, (variable, repeated) :: map)
          | VRigid (variable, [ EProj (field, _) ])
            when field < field_limit
                 && (not (mapped variable map))
                 && (not (mapped (projected_key variable field) map))
                 && not (nested_under variable field map) ->
              Some (domain + 1, (projected_key variable field, domain) :: map)
          | VRigid (variable, [ EProj (outer, _); EProj (inner, _) ])
            when inner < field_limit && outer < field_limit
                 && (not (mapped variable map))
                 && (not (mapped (projected_key variable inner) map))
                 && not (mapped (nested_key variable inner outer) map) ->
              Some (domain + 1, (nested_key variable inner outer, domain) :: map)
          | VCon (constructor, fields)
            when let data = (constructor_info st constructor).datatype in
                 eta_record st data
                 && not (Array.exists Fun.id (datatype_info st data).irrelevant)
            -> (
              match invert_fields st map domain fields with
              | Some map ->
                  Some (domain + 1, (record_key domain, constructor) :: map)
              | None -> None)
          | VDef (head, _) when head = erased ->
              (* An irrelevant argument cannot be matched on and any value
                 can stand for it, so it is not inverted: the solution
                 ignores it. Upstream also keeps an irrelevant variable for
                 irrelevant uses in the solution; agx does not, so such a
                 solution escapes the scope and stays unsolved. *)
              Some (domain + 1, map)
          | _ -> None))
  | EProj _ :: _ -> None

(* The fields of a record constructor in the parameter at [domain], last
   field first: each a distinct variable, or a projection or a projection
   of a projection of one, that no other argument mentions. The unique
   constructor of a fieldless eta record contributes no variables. *)
and invert_fields st (map @ local) domain fields = exclave_
  let count = List.length fields in
  let rec go (map @ local) index fields = exclave_
    match fields with
    | [] -> Some map
    | field :: rest -> (
        let next key = exclave_
          go ((key, field_position domain index) :: map) (index - 1) rest
        in
        match force st field with
        | VCon (id, [])
          when let info = constructor_info st id in
               info.fields = 0
               &&
               match (global st info.datatype).definition with
               | Datatype
                   {
                     record = true;
                     eta = true;
                     defined = true;
                     constructors = [| only |];
                     projections = [||];
                     _;
                   } ->
                   only = id
               | _ -> false ->
            (* In [lift tt], the declaration of [tt] guarantees eta.
               Skip its empty inverse but keep the other field positions. *)
            go map (index - 1) rest
        | VRigid (variable, [])
          when (not (mapped variable map)) && not (projected variable map) ->
            next variable
        | VRigid (variable, [ EProj (inner, _) ])
          when inner < field_limit
               && (not (mapped variable map))
               && (not (mapped (projected_key variable inner) map))
               && not (nested_under variable inner map) ->
            next (projected_key variable inner)
        | VRigid (variable, [ EProj (outer, _); EProj (inner, _) ])
          when inner < field_limit && outer < field_limit
               && (not (mapped variable map))
               && (not (mapped (projected_key variable inner) map))
               && not (mapped (nested_key variable inner outer) map) ->
            next (nested_key variable inner outer)
        | VRigid (variable, EProj _ :: _)
          when match position variable map with
               | This at -> at >= 0
               | Null -> false ->
            (* A match that solves [fst x = fst y] refines [y] to
               [(fst x , snd y)], where upstream eta-expands both variables
               and binds [x₁], [x₂], and [y₂]. The field [fst x] is then
               determined by the earlier argument [x], which the solution
               reads instead. *)
            go map (index - 1) rest
        | _ -> None)
  in
  if count >= field_limit then None else go map (count - 1) fields

let invert st spine = exclave_ invert_spine st spine
let absent = -2
let min_dense_width = 32
let max_dense_width = 4096

(* A dense table is worthwhile only when both the argument count and the
   addressable context justify it. Inspect raw values without forcing them:
   anything that needs reduction or uses a projected key takes the slow path. *)
let[@zero_alloc strict] rec dense_width level width = function
  | [] -> if width >= min_dense_width && level <= 4 * width then width else 0
  | EApp (VRigid (variable, [])) :: rest
    when width < max_dense_width && variable >= 0 && variable < level ->
      dense_width level (width + 1) rest
  | _ -> 0

external make_positions : int -> int -> int array @ local @@ portable
  = "%makearray_dynamic"

let[@zero_alloc] rec fill_positions (positions : int array @ local) slot =
  function
  | [] -> ()
  | EApp (VRigid (variable, [])) :: rest ->
      positions.(variable) <-
        (if positions.(variable) = absent then slot else repeated);
      fill_positions positions (slot - 1) rest
  | _ -> raise (Internal "non-variable argument in a dense inverse")

type inverse =
  | Identity
  | Sparse of (int * int) list
  | Dense of int array
  | Eta_pair of (int * int) list * int * int

let[@zero_alloc strict] rigid_position domain codomain (inverse @ local)
    variable =
  match inverse with
  | Identity ->
      if variable >= 0 && variable < codomain then This variable else Null
  | Sparse map | Eta_pair (map, _, _) -> position variable map
  | Dense positions ->
      let level = Array.length positions in
      if variable < 0 || variable >= codomain then Null
      else if variable >= level then This (domain - (codomain - variable))
      else
        let slot = positions.(variable) in
        if slot = absent then Null else This slot

let extend domain codomain (inverse @ local) @ local =
  match inverse with
  | Sparse map -> exclave_ Sparse ((codomain, domain) :: map)
  | Eta_pair (map, source, constructor) ->
      exclave_ Eta_pair ((codomain, domain) :: map, source, constructor)
  | Identity | Dense _ -> inverse

(* The variables of a context of [level] slots that a term mentions. *)
let free_variables level term =
  let rec go depth found = function
    | Var index ->
        if index >= depth then
          let variable = level - 1 - (index - depth) in
          if List.mem variable found then found else variable :: found
        else found
    | Def _ | Con _ | Meta _ | Lit _ -> found
    | Lam (_, body) -> go (depth + 1) found body
    | Pi (binder, domain, body) ->
        let found =
          match binder.tactic with
          | Some tactic -> go depth found tactic
          | None -> found
        in
        let found =
          match binder.transport_levels with
          | Open_levels (d, c) -> go depth (go depth found d) c
          | _ -> found
        in
        go (depth + 1) (go depth found domain) body
    | App (fn, argument) -> go depth (go depth found fn) argument
    | Proj (record, _, _) -> go depth found record
    | Sort (Universe level | Proposition level | Strict level) ->
        go depth found level
    | Sort
        ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
        | Level_universe | Size_universe ) ->
        found
  in
  go 0 [] term

(* The solution's term for an argument at [position]: its parameter, or
   the projection of a field of a record constructor there. *)
let parameter st domain (inverse @ local) at =
  if at > repeated then Var (domain - at - 1)
  else
    let code = -at - 3 in
    let slot = code / field_limit and field = code mod field_limit in
    match inverse with
    | Sparse map | Eta_pair (map, _, _) -> (
        match position (record_key slot) map with
        | This constructor ->
            let data = (constructor_info st constructor).datatype in
            Proj
              ( Var (domain - slot - 1),
                field,
                (datatype_info st data).projections.(field) )
        | Null -> raise (Internal "record argument without its constructor"))
    | Identity | Dense _ -> raise (Internal "record argument in a full inverse")

(* A solution cannot contain its own metavariable. An occurrence through
   a projection can disappear when a later equation supplies a constructor,
   even if the projected field is then applied. Leave the original equation
   for retry in that case. *)
let rec reject_occurrence st = function
  | [] -> raise Mismatch
  | EProj _ :: _ -> raise Exit
  | EApp _ :: rest ->
      tick st;
      reject_occurrence st rest

(* Quote [value] from a context of [codomain] variables into the body of a
   solution with [domain] parameters. [Exit] asks the caller to wait. *)
let rec rename_with st meta domain codomain (inverse @ local) value =
  enter st;
  let term =
    match
      match value with
      | VCall _ when st.call_inference <> Unique -> value
      | _ -> force_for_quote st value
    with
    | VRigid (variable, spine) -> (
        match rigid_position domain codomain inverse variable with
        | This position when position = repeated -> raise Exit
        | This position ->
            rename_spine st meta domain codomain inverse
              (parameter st domain inverse position)
              spine
        | Null -> (
            (* Not an argument itself, but perhaps its projection is: the
               innermost elimination is the last of the spine. *)
            match inverse with
            | Identity | Dense _ -> raise Exit
            | Eta_pair (map, source, constructor) when variable = source ->
                (* The spine supplies both fields of this eta record. Look
                   them up under the current binders, including inside a
                   blocked call. Preserve all eliminations on the record. *)
                let field index =
                  match position (projected_key source index) map with
                  | This slot when slot >= 0 -> Var (domain - slot - 1)
                  | _ -> raise Exit
                in
                let pair = App (App (Con constructor, field 0), field 1) in
                rename_spine st meta domain codomain inverse pair spine
            | Sparse map | Eta_pair (map, _, _) -> (
                let argument key rest =
                  match position key map with
                  | This position when position = repeated -> raise Exit
                  | This position ->
                      rename_spine st meta domain codomain inverse
                        (parameter st domain inverse position)
                        (List.rev rest)
                  | Null -> raise Exit
                in
                match List.rev spine with
                | EProj (inner, _) :: EProj (outer, _) :: rest
                  when inner < field_limit && outer < field_limit
                       && not (mapped (projected_key variable inner) map) ->
                    argument (nested_key variable inner outer) rest
                | EProj (field, _) :: outer when field < field_limit ->
                    argument (projected_key variable field) outer
                | _ -> raise Exit)))
    | VFlex (other, spine) -> (
        if other = meta then reject_occurrence st spine;
        match
          match inverse with
          | (Sparse map | Eta_pair (map, _, _)) when st.metas.(other).frozen ->
              position (frozen_key other) map
          | _ -> Null
        with
        | This position -> Var (domain - position - 1)
        | Null -> flexible st meta domain codomain inverse (Meta other) spine)
    (* A pattern lambda can bind a field by a local function that also
       receives the enclosing parameters. Pruning may drop those unused
       parameters while retaining the record. Retry only the actual rigid
       projection, which must itself fit the same inverse substitution. *)
    | VCall (id, spine, (VRigid (_, EProj _ :: _) as field)) -> (
        let depth = st.depth in
        try flexible st meta domain codomain inverse (Def id) spine
        with Exit ->
          st.depth <- depth;
          rename_with st meta domain codomain inverse field)
    | VCall (id, spine, _) | VBlocked (id, spine, _) ->
        flexible st meta domain codomain inverse (Def id) spine
    | VDef (id, spine)
      when st.faces.path >= 0 && id <> erased && awaits_arguments st id ->
        (* A checked definition waiting for an interval can discard
           arguments when eta comparison supplies the point. *)
        flexible st meta domain codomain inverse (Def id) spine
    | VDef (id, spine) | VField_transport (id, spine) ->
        rename_spine st meta domain codomain inverse (Def id) spine
    | VCon (constructor, fields) ->
        rename_fields st meta domain codomain inverse constructor fields
    | VLam (binder, closure) ->
        Lam
          ( binder,
            rename_with st meta (domain + 1) (codomain + 1)
              (extend domain codomain inverse)
              (instantiate st closure (VRigid (codomain, []))) )
    | VPi (binder, type_, closure) ->
        Pi
          ( rename_binder st meta domain codomain inverse binder closure,
            rename_with st meta domain codomain inverse type_,
            rename_with st meta (domain + 1) (codomain + 1)
              (extend domain codomain inverse)
              (instantiate st closure (VRigid (codomain, []))) )
    | VSort (VUniverse level) ->
        Sort (Universe (rename_with st meta domain codomain inverse level))
    | VSort (VProposition level) ->
        Sort (Proposition (rename_with st meta domain codomain inverse level))
    | VSort (VOmega level) -> Sort (Omega level)
    | VSort (VStrict level) ->
        Sort (Strict (rename_with st meta domain codomain inverse level))
    | VSort (VStrict_omega level) -> Sort (Strict_omega level)
    | VSort (VProposition_omega level) -> Sort (Proposition_omega level)
    | VSort VInterval_universe -> Sort Interval_universe
    | VSort VLevel_universe -> Sort Level_universe
    | VSort VSize_universe -> Sort Size_universe
    | VLit literal -> Lit literal
    | VLevel (constant, atoms) ->
        level_term constant (rename_atoms st meta domain codomain inverse atoms)
  in
  st.depth <- st.depth - 1;
  term

(* A tactic belongs to the type. Transport levels are optional
   evidence: a variable can occur in the inferred sort without
   being a parameter of the solution. Keep a representable pair
   or fall back to structural transport, never a dangling index. *)
and rename_binder st meta domain codomain (inverse @ local) binder closure =
  let rename term =
    rename_with st meta domain codomain inverse (eval st closure.env term)
  in
  let binder =
    match binder.tactic with
    | None -> binder
    | Some tactic -> { binder with tactic = Some (rename tactic) }
  in
  match binder.transport_levels with
  | Open_levels (d, c) ->
      let depth = st.depth in
      let transport_levels =
        try Open_levels (rename d, rename c) with
        | Exit ->
            st.depth <- depth;
            (* A level meta can still shed the extra argument when its
               enclosing application discharges its type obligations.
               Retry before discarding the Pi's transport evidence. *)
            let waiting term =
              match force st (eval st closure.env term) with
              | VFlex (id, _ :: _) -> id <> meta && not st.metas.(id).frozen
              | _ -> false
            in
            if st.faces.path >= 0 && (waiting d || waiting c) then raise Exit;
            Unknown_levels
        | Mismatch ->
            st.depth <- depth;
            Unknown_levels
      in
      { binder with transport_levels }
  | _ -> binder

(* Upstream's occurs check fails only for a strongly rigid occurrence. Under
   another metavariable or a stuck call, the occurrence may still vanish, so
   the equation waits instead. *)
and flexible st meta domain codomain (inverse @ local) head spine =
  try rename_spine st meta domain codomain inverse head spine
  with Mismatch -> raise Exit

and rename_spine st meta domain codomain (inverse @ local) head spine =
  match spine with
  | [] -> head
  | EApp argument :: rest ->
      let fn = rename_spine st meta domain codomain inverse head rest in
      App (fn, rename_with st meta domain codomain inverse argument)
  | EProj (field, projection) :: rest ->
      Proj
        ( rename_spine st meta domain codomain inverse head rest,
          field,
          projection )

and rename_fields st meta domain codomain (inverse @ local) constructor =
  function
  | [] -> Con constructor
  | field :: rest ->
      let head =
        rename_fields st meta domain codomain inverse constructor rest
      in
      App (head, rename_with st meta domain codomain inverse field)

and rename_atoms st meta domain codomain (inverse @ local) = function
  | [] -> []
  | (atom, offset) :: rest ->
      (rename_with st meta domain codomain inverse atom, offset)
      :: rename_atoms st meta domain codomain inverse rest

let rename st meta domain codomain (map @ local) value =
  rename_with st meta domain codomain (stack_ Sparse map) value [@nontail]

let rename_pair st meta domain codomain (map @ local) ~source ~constructor value
    =
  rename_with st meta domain codomain
    (stack_ Eta_pair (map, source, constructor))
    value [@nontail]

let rename_full st meta level value =
  rename_with st meta level level Identity value

type solution = { arity : int; body : term @@ global }

let rename_pattern st meta level spine value @ local =
  let width =
    if level < min_dense_width || level > max_dense_width then 0
    else dense_width level 0 spine
  in
  if width <> 0 then (
    let positions = make_positions level absent in
    fill_positions positions (width - 1) spine;
    let body = rename_with st meta width level (stack_ Dense positions) value in
    exclave_ Some { arity = width; body })
  else
    match invert st spine with
    | None -> None
    | Some (arity, map) ->
        let body = rename st meta arity level map value in
        exclave_ Some { arity; body }
