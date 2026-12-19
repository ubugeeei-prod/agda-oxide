include Rename_inverse

let absent = -2
let min_dense_width = 32
let max_dense_width = 4096

(* Use a dense table only for raw variables in a sufficiently dense
   context. The slow path forces operands and handles projected keys. *)
let[@zero_alloc strict] rec dense_width level width = function
  | [] -> if width >= min_dense_width && level <= 4 * width then width else 0
  | Term.EApp { Term.operand_raw = Term.VRigid (variable, []) } :: rest
    when width < max_dense_width && variable >= 0 && variable < level ->
      dense_width level (width + 1) rest
  | _ -> 0

external make_positions : int -> int -> int array @ local @@ portable
  = "%makearray_dynamic"

(* Only after [dense_width] accepted the same spine, so every argument is a
   raw variable and its operand needs no observation. *)
let[@zero_alloc] rec fill_positions (positions : int array @ local) slot =
  function
  | [] -> ()
  | Term.EApp { Term.operand_raw = Term.VRigid (variable, []) } :: rest ->
      positions.(variable) <-
        (if positions.(variable) = absent then slot else repeated);
      fill_positions positions (slot - 1) rest
  | _ -> raise (Term.Internal "non-variable argument in a dense inverse")

type inverse =
  | Identity
  (* Inside a rigidly blocked projection, up to the next binder. *)
  | Projected_identity
  | Sparse of (int * int) list * Eval.Recent.t or_null @@ global
  | Dense of int array
  | Eta_pair of (int * int) list * int * int

let[@zero_alloc strict] rigid_position domain codomain (inverse @ local)
    variable =
  match inverse with
  | Identity | Projected_identity ->
      if variable >= 0 && variable < codomain then This variable else Null
  | Sparse (map, _) | Eta_pair (map, _, _) -> position variable map
  | Dense positions ->
      let level = Array.length positions in
      if variable < 0 || variable >= codomain then Null
      else if variable >= level then This (domain - (codomain - variable))
      else
        let slot = positions.(variable) in
        if slot = absent then Null else This slot

let extend domain codomain (inverse @ local) @ local =
  match inverse with
  | Sparse (map, recent) -> exclave_ Sparse ((codomain, domain) :: map, recent)
  | Eta_pair (map, source, constructor) ->
      exclave_ Eta_pair ((codomain, domain) :: map, source, constructor)
  | Projected_identity -> Identity
  | Identity | Dense _ -> inverse

(* The variables of a context of [level] slots that a term mentions. *)
let free_variables level term =
  let rec go depth found = function
    | Term.Var index ->
        if index >= depth then
          let variable = level - 1 - (index - depth) in
          if List.mem variable found then found else variable :: found
        else found
    | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _ -> found
    | Term.Lam (_, body) -> go (depth + 1) found body
    | Term.Pi (binder, domain, body) ->
        let found =
          match binder.Term.tactic with
          | Some tactic -> go depth found tactic
          | None -> found
        in
        let found =
          match binder.transport_levels with
          | Term.Open_levels (d, c) -> go depth (go depth found d) c
          | _ -> found
        in
        go (depth + 1) (go depth found domain) body
    | Term.App (fn, argument) -> go depth (go depth found fn) argument
    | Term.Proj (record, _, _) -> go depth found record
    | Term.Sort
        (Term.Universe level | Term.Proposition level | Term.Strict level) ->
        go depth found level
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        found
  in
  go 0 [] term

(* The solution's term for an argument at [position]: its parameter, or
   the projection of a field of a record constructor there. *)
let parameter st domain (inverse @ local) at =
  if at > repeated then Term.Var (domain - at - 1)
  else
    let code = -at - 3 in
    let slot = code / field_stride and field = code mod field_stride in
    match inverse with
    | Sparse (map, _) | Eta_pair (map, _, _) -> (
        match position (record_key slot) map with
        | This constructor ->
            let data = (Term.constructor_info st constructor).Term.datatype in
            let projections = (Term.datatype_info st data).Term.projections in
            let root = Term.Var (domain - slot - 1) in
            if Array.length projections = 2 && field >= 2 then
              let rec select path =
                let parent =
                  if path < 2 then root else select ((path - 2) / 2)
                in
                let side = path mod 2 in
                Term.Proj (parent, side, projections.(side))
              in
              select field
            else Term.Proj (root, field, projections.(field))
        | Null ->
            raise (Term.Internal "record argument without its constructor"))
    | Identity | Projected_identity | Dense _ ->
        raise (Term.Internal "record argument in a full inverse")

(* A solution cannot contain its own metavariable. An occurrence through
   a projection can disappear when a later equation supplies a constructor,
   even if the projected field is then applied. Leave the original equation
   for retry in that case. *)
let rec reject_occurrence st = function
  | [] -> raise Term.Mismatch
  | Term.EProj _ :: _ -> raise Exit
  | Term.EApp _ :: rest ->
      Term.tick st;
      reject_occurrence st rest

(* Steps for renaming the unfolded value of a call retained in unique mode. *)
let unfolded_budget = 8192

let path_eliminator st id =
  id >= 0
  && id < Term.global_count st
  && (Term.global st id).Term.definition = Term.Primitive Term.Path_apply

(* Quote [value] from a context of [codomain] variables into the body of a
   solution with [domain] parameters. [Exit] asks the caller to wait. *)
let rec rename_with st meta domain codomain (inverse @ local) value =
  Term.enter st;
  let read () =
    match
      match value with
      | Term.VCall _ -> value
      | _ -> Eval.force_for_quote st value
    with
    | Term.VRigid (variable, spine) -> (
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
            | Identity | Projected_identity | Dense _ -> raise Exit
            | Eta_pair (map, source, constructor) when variable = source ->
                (* The spine supplies both fields of this eta record. Look
                   them up under the current binders, including inside a
                   blocked call. Preserve all eliminations on the record. *)
                let field index =
                  match position (projected_key source index) map with
                  | This slot when slot >= 0 -> Term.Var (domain - slot - 1)
                  | _ -> raise Exit
                in
                let pair =
                  Term.App (Term.App (Term.Con constructor, field 0), field 1)
                in
                rename_spine st meta domain codomain inverse pair spine
            | Sparse (map, _) | Eta_pair (map, _, _) -> (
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
                | Term.EProj (inner, _) :: Term.EProj (outer, _) :: rest
                  when inner < field_limit && outer < field_limit
                       && not (mapped (projected_key variable inner) map) ->
                    argument (nested_key variable inner outer) rest [@nontail]
                | Term.EProj (field, _) :: outer when field < field_limit ->
                    argument (projected_key variable field) outer [@nontail]
                | _ -> raise Exit)))
    | Term.VFlex (other, spine) -> (
        if other = meta then reject_occurrence st spine;
        match
          match inverse with
          | (Sparse (map, _) | Eta_pair (map, _, _))
            when st.metas.(other).Term.frozen ->
              position (frozen_key other) map
          | _ -> Null
        with
        | This position -> Term.Var (domain - position - 1)
        | Null ->
            flexible st meta domain codomain inverse (Term.Meta other) spine)
    (* Pruning can remove parameters of a projection or the intermediate
       type of a composite map. Preserve a call that still fits. Otherwise
       check the entire reduced result against the same inverse, including
       the indices of a pointwise equality and both map applications. *)
    | Term.VCall (id, [], Term.VPending _)
      when Eval.returns_recursive_field st id ->
        (* The closed definition contains just a constructor and its own
           name. Opening it would copy the same tail without end. *)
        Term.tick st;
        Term.Def id
    | Term.VCall (id, spine, result) when st.call_inference = Term.Unique -> (
        (* No argument is inferred from this call. Rename its unfolded
           value as before, unless that exceeds a small budget; then keep
           the call itself if it fits the solution's scope. *)
        let depth = st.depth
        and saved = st.fuel in
        let limit = min saved unfolded_budget in
        st.fuel <- limit;
        match rename_with st meta domain codomain inverse result with
        | term ->
            st.fuel <- saved - (limit - st.fuel);
            term
        | exception Term.Resource_exhausted Term.Steps when saved > limit ->
            st.fuel <- saved - limit;
            st.depth <- depth;
            flexible st meta domain codomain inverse (Term.Def id) spine
        | exception error ->
            st.fuel <- saved - (limit - st.fuel);
            raise error)
    | Term.VCall (id, spine, result) -> (
        let depth = st.depth in
        try flexible st meta domain codomain inverse (Term.Def id) spine
        with Exit ->
          st.depth <- depth;
          let retry =
            match result with
            (* A retained path eliminator only folds its image. *)
            | _ when path_eliminator st id -> true
            | Term.VRigid (_, Term.EProj _ :: _) -> true
            | _
              when st.call_inference <> Term.Lossy
                   || st.operand_capture <> None || Eval.rewriting_active st ->
                false
            | Term.VRigid (_, [ Term.EApp _ ]) -> true
            (* A composition call can keep a pruned carrier in its
               hidden arguments. Open only the ordinary lambda for
               [fun x -> f (g x)] and rename both maps under the fresh
               binder, including any arguments captured by either one. *)
            | Term.VLam
                ( {
                    visibility = Term.Explicit;
                    erased = false;
                    irrelevant = false;
                    tactic = None;
                    transport_levels =
                      Term.Unknown_levels | Term.Closed_levels _;
                    _;
                  },
                  {
                    body =
                      Term.App (Term.Var f, Term.App (Term.Var g, Term.Var 0));
                    _;
                  } )
              when f > 0 && g > 0 ->
                Term.tick st;
                true
            (* A pruned level can still occur in the parameters of calls
               under a reconstructed pair. Retry a rigid result or that
               pair's constructor under the same complete inverse. *)
            | (Term.VRigid _ | Term.VDef _)
              when match inverse with Eta_pair _ -> true | _ -> false ->
                true
            (* A section call may retain a parameter absent from the
               image of an abstract operation, a pair or an applied
               field. Recheck the entire image in the pruned context. *)
            | Term.VBlocked (head, Term.EApp _ :: _, blocker)
              when head >= 0
                   && (blocker = Term.undefined head || blocker = Term.rigid) ->
                true
            | Term.VRigid (_, Term.EApp _ :: rest) ->
                let rec projected = function
                  | [ Term.EProj _ ] -> true
                  | (Term.EApp _ | Term.EProj _) :: args ->
                      Term.tick st;
                      projected args
                  | _ -> false
                in
                projected rest
            | Term.VCon (id, [ _; _ ])
              when id >= 0
                   && id < Term.global_count st
                   &&
                   let info = Term.constructor_info st id in
                   Term.eta_record st info.datatype
                   || (not (Term.datatype_info st info.datatype).record)
                      && info.fields = 2 ->
                true
            | Term.VCon (id, _) -> (
                match inverse with
                | Eta_pair (_, _, pair) -> id = pair
                | _ -> false)
            | Term.VDef (head, Term.EApp _ :: _) when head >= 0 -> (
                match (Term.global st head).definition with
                | Term.Datatype data ->
                    data.defined && (not data.record) && data.indices > 0
                | _ -> false)
            | _ -> false
          in
          if not retry then raise Exit;
          rename_with st meta domain codomain inverse result)
    | Term.VBlocked (id, (Term.EProj _ :: _ as spine), blocker)
      when blocker = Term.rigid
           && (match inverse with Identity -> true | _ -> false)
           && Eval.Readback.can_close_handler st meta ->
        flexible st meta domain codomain Projected_identity (Term.Def id) spine
    | Term.VBlocked (id, spine, _) ->
        flexible st meta domain codomain inverse (Term.Def id) spine
    | Term.VPending _ -> assert false
    | Term.VDef (id, spine)
      when st.faces.path >= 0 && id <> Term.erased
           && Eval.awaits_arguments st id ->
        (* A checked definition waiting for an interval can discard
           arguments when eta comparison supplies the point. *)
        flexible st meta domain codomain inverse (Term.Def id) spine
    | Term.VDef (id, spine) | Term.VField_transport (id, spine) ->
        rename_spine st meta domain codomain inverse (Term.Def id) spine
    | Term.VCon (constructor, fields) ->
        rename_fields st meta domain codomain inverse constructor fields
    | Term.VLam (binder, closure) -> (
        let result =
          (* A binary quotient handler takes three points and a path.
             Only try the bounded copy for this application shape. *)
          match inverse with
          | Projected_identity when Eval.Readback.handler_body closure.body ->
              Eval.Readback.close_handler st meta domain binder closure
          | _ -> Null
        in
        match result with
        | This t -> t
        | Null ->
            Term.Lam
              ( binder,
                rename_with st meta (domain + 1) (codomain + 1)
                  (extend domain codomain inverse)
                  (Eval.instantiate st closure (Term.VRigid (codomain, []))) ))
    | Term.VPi (binder, type_, closure) ->
        Term.Pi
          ( rename_binder st meta domain codomain inverse binder closure,
            rename_with st meta domain codomain inverse type_,
            rename_with st meta (domain + 1) (codomain + 1)
              (extend domain codomain inverse)
              (Eval.instantiate st closure (Term.VRigid (codomain, []))) )
    | Term.VSort (Term.VUniverse level) ->
        Term.Sort
          (Term.Universe (rename_with st meta domain codomain inverse level))
    | Term.VSort (Term.VProposition level) ->
        Term.Sort
          (Term.Proposition (rename_with st meta domain codomain inverse level))
    | Term.VSort (Term.VOmega level) -> Term.Sort (Term.Omega level)
    | Term.VSort (Term.VStrict level) ->
        Term.Sort
          (Term.Strict (rename_with st meta domain codomain inverse level))
    | Term.VSort (Term.VStrict_omega level) ->
        Term.Sort (Term.Strict_omega level)
    | Term.VSort (Term.VProposition_omega level) ->
        Term.Sort (Term.Proposition_omega level)
    | Term.VSort Term.VInterval_universe -> Term.Sort Term.Interval_universe
    | Term.VSort Term.VLevel_universe -> Term.Sort Term.Level_universe
    | Term.VSort Term.VSize_universe -> Term.Sort Term.Size_universe
    | Term.VLit literal -> Term.Lit literal
    | Term.VLevel (constant, atoms) ->
        Eval.level_term constant
          (rename_atoms st meta domain codomain inverse atoms)
  in
  let term =
    match inverse with
    | Sparse (_, This table) ->
        (* One sparse inverse has a fixed target. Its only extensions add
           matching fresh binders, so the source level determines every
           new slot. Publish only after scope and occurrence checks. *)
        Eval.Recent.read table codomain value
          ~captures:Eval.Recent.Reopened_variables
          ~hit:(fun () -> Term.tick st)
          read
    | _ -> read ()
  in
  st.depth <- st.depth - 1;
  term

(* A tactic belongs to the type. Transport levels are optional
   evidence: a variable can occur in the inferred sort without
   being a parameter of the solution. Keep a representable pair
   or fall back to structural transport, never a dangling index. *)
and rename_binder st meta domain codomain (inverse @ local) binder closure =
  let rename term =
    rename_with st meta domain codomain inverse
      (Eval.eval st closure.Term.env term)
  in
  let binder =
    match binder.Term.tactic with
    | None -> binder
    | Some tactic -> { binder with Term.tactic = Some (rename tactic) }
  in
  match binder.Term.transport_levels with
  | Term.Open_levels (d, c) ->
      let depth = st.Term.depth in
      let transport_levels =
        try Term.Open_levels (rename d, rename c) with
        | Exit ->
            st.depth <- depth;
            (* A level meta can still shed the extra argument when its
               enclosing application discharges its type obligations.
               Retry before discarding the Pi's transport evidence. *)
            let waiting term =
              match Eval.force st (Eval.eval st closure.env term) with
              | Term.VFlex (id, _ :: _) ->
                  id <> meta && not st.metas.(id).Term.frozen
              | _ -> false
            in
            if st.faces.path >= 0 && (waiting d || waiting c) then raise Exit;
            Term.Unknown_levels
        | Term.Mismatch ->
            st.depth <- depth;
            Term.Unknown_levels
      in
      { binder with Term.transport_levels }
  | _ -> binder

(* Under another meta or a stuck call an occurrence can still vanish. *)
and flexible st meta domain codomain (inverse @ local) head spine =
  try rename_spine st meta domain codomain inverse head spine
  with Term.Mismatch -> raise Exit

and rename_spine ?(receiver = false) st meta domain codomain (inverse @ local)
    head spine =
  match spine with
  | [] -> head
  | Term.EApp argument :: rest ->
      let argument = Eval.force_operand st argument in
      let fn = rename_spine st meta domain codomain inverse head rest in
      let arg =
        match argument with
        | Term.VCall (id, args, Term.VCon _)
          when receiver && st.call_inference = Term.Unique -> (
            let depth = st.depth in
            (* Keep the projected index only if all call arguments fit. *)
            try
              rename_with st meta domain codomain inverse (Term.VDef (id, args))
            with Exit | Term.Mismatch ->
              st.depth <- depth;
              rename_with st meta domain codomain inverse argument)
        | _ -> rename_with st meta domain codomain inverse argument
      in
      Term.App (fn, arg)
  | Term.EProj (field, projection) :: rest ->
      Term.Proj
        ( rename_spine ~receiver:true st meta domain codomain inverse head rest,
          field,
          projection )

and rename_fields st meta domain codomain (inverse @ local) constructor =
  function
  | [] -> Term.Con constructor
  | field :: rest ->
      (* A recursive instance trial can duplicate a subtree at each level.
         Charge each field as it is copied, even if the trial rolls back. *)
      if st.Term.solution_trail <> None then Term.tick st;
      let field = Eval.force_operand st field in
      let head =
        rename_fields st meta domain codomain inverse constructor rest
      in
      Term.App (head, rename_with st meta domain codomain inverse field)

and rename_atoms st meta domain codomain (inverse @ local) = function
  | [] -> []
  | (atom, offset) :: rest ->
      (rename_with st meta domain codomain inverse atom, offset)
      :: rename_atoms st meta domain codomain inverse rest

let rename st meta domain codomain (map @ local) value =
  if
    st.Term.faces.path >= 0 && st.operand_capture = None
    && not (Eval.rewriting_active st)
  then
    Eval.with_transport_bounds st (fun () ->
        let recent = Eval.Recent.create () in
        rename_with st meta domain codomain
          (stack_ Sparse (map, This recent))
          value [@nontail])
    [@nontail]
  else
    rename_with st meta domain codomain
      (stack_ Sparse (map, Null))
      value [@nontail]

let rename_pair st meta domain codomain (map @ local) ~source ~constructor value
    =
  rename_with st meta domain codomain
    (stack_ Eta_pair (map, source, constructor))
    value [@nontail]

let rename_full st meta level value =
  rename_with st meta level level Identity value

type solution = { arity : int; body : Term.term @@ global }

(* In [?m Γ r (r.x) = r.y args], only r supplies the distinct field y.
   Forbid every further use of r while reading the arguments. *)
let sibling_field ~projection st meta level spine value @ local =
  match spine with
  | Term.EApp last :: prefix -> (
      match Eval.force st (Eval.force_operand st last) with
      | Term.VCon _
        when st.operand_capture = None && not (Eval.rewriting_active st) -> (
          match value with
          | Term.VRigid (source, (Term.EProj _ :: _ as fields))
            when List.for_all
                   (function
                     | Term.EProj _ ->
                         Term.tick st;
                         true
                     | _ -> false)
                   fields -> (
              match independent_projection st source spine with
              | Some (arity, index) ->
                  let body =
                    rename st meta arity level
                      [ (source, arity - 1 - index) ]
                      value
                  in
                  exclave_ Some { arity; body }
              | None -> None)
          | _ -> None)
      | Term.VRigid (owner, [ Term.EProj (field, first) ]) -> (
          match Eval.force st value with
          | Term.VRigid (source, result) when source = owner -> (
              let rec distinct = function
                | [ Term.EApp _; Term.EProj (index, second) ]
                  when index <> field -> (
                    match projection first with
                    | Some (data, slot)
                      when slot = field && Term.eta_record st data ->
                        let info = Term.datatype_info st data in
                        let owns i id =
                          i >= 0
                          && i < Array.length info.Term.projections
                          && info.projections.(i) = id
                          && not (Term.irrelevant_field info i)
                        in
                        info.defined && owns field first && owns index second
                    | _ -> false)
                | _ :: rest ->
                    Term.tick st;
                    distinct rest
                | [] -> false
              in
              match invert_spine st Null prefix with
              | Some (width, map) when distinct result -> (
                  match position owner map with
                  | This slot when slot >= 0 ->
                      let arity = width + 1 in
                      let inverse =
                        stack_ Sparse ((owner, repeated) :: map, Null)
                      in
                      let body =
                        rename_spine st meta arity level inverse
                          (Term.Var (width - slot))
                          result
                      in
                      exclave_ Some { arity; body }
                  | _ -> None)
              | _ -> None)
          | _ -> None)
      | _ -> None)
  | _ -> None

(* A split can rebuild an eta record with one field determined by a
   neutral call. That field has no inverse. Keep only the remaining
   projections, checked against the same receiver, and bare arguments. *)
let refined_inverse st meta spine = exclave_
  let fields (map @ local) slot constructor values = exclave_
    let data = (Term.constructor_info st constructor).Term.datatype in
    let info = Term.datatype_info st data in
    let count = Array.length info.Term.projections in
    let rec check (map @ local) owner changed index = function
      | [] when index = -1 && changed && owner >= 0 ->
          exclave_ Some ((record_key slot, constructor) :: map)
      | field :: rest when index >= 0 && not (Term.irrelevant_field info index)
        -> (
          Term.tick st;
          match Eval.force st (Eval.force_operand st field) with
          | Term.VRigid (x, [ Term.EProj (i, id) ])
            when (owner < 0 || x = owner)
                 && i = index
                 && info.projections.(i) = id
                 && not (mapped x map) ->
              exclave_
              check
                ((projected_key x i, field_position slot i) :: map)
                x changed (index - 1) rest
          | Term.VBlocked (_, _, reason)
            when (not changed) && reason = Term.rigid ->
              exclave_ check map owner true (index - 1) rest
          | _ -> None)
      | _ -> None
    in
    if
      count > 1 && count < field_limit && info.defined
      && Term.eta_record st data
    then check map (-1) false (count - 1) values
    else None
  in
  let arity = List.length spine in
  let rec go (map @ local) found slot args = exclave_
    match args with
    | [] when found -> Some (arity, map)
    | Term.EApp arg :: rest -> (
        Term.tick st;
        match Eval.force st (Eval.force_operand st arg) with
        | Term.VRigid (x, []) when not (mapped x map || projected x map) ->
            go ((x, slot) :: map) found (slot - 1) rest
        | Term.VCon (id, values) when not found -> (
            match fields map slot id values with
            | Some map -> go map true (slot - 1) rest
            | None -> None)
        | _ -> None)
    | _ -> None
  in
  if
    st.Term.operand_capture <> None
    || Eval.rewriting_active st || st.metas.(meta).kept
  then None
  else go [] false (arity - 1) spine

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
    let target =
      match value with
      | Term.VRigid (x, ([] | [ Term.EProj _ ])) -> This x
      | _ -> Null
    in
    match invert_spine st target spine with
    | None -> (
        match refined_inverse st meta spine with
        | None -> None
        | Some (arity, map) ->
            let body = rename st meta arity level map value in
            exclave_ Some { arity; body })
    | Some (arity, map) ->
        let body = rename st meta arity level map value in
        exclave_ Some { arity; body }
