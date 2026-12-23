module Application = Eval_application
module Fields = Eval_fields
module Identity = Eval_identity
module Interval = Eval_interval
module Operands = Eval_operands
module Readback = Eval_readback
module SplitCompositions = Eval_split_compositions
module Compositions = Eval_compositions
module IdentityIndex = Eval_identity_index
module ReductionRules = Eval_reduction_rules
module TransportedFields = Eval_transported_fields

(* Observe one or two fields immediately after applying a projected
   function. Each fused body consumes its ordinary depth and step. A
   miss on the second field still projects the first helper's result. *)
let rec project_application (engine : Operands.engine) st env fn arg i p j q =
  let arg = engine.eval st env arg in
  let fn = engine.eval st env fn in
  let finish value = if j < 0 then value else project engine st value j q in
  let ordinary () = finish (project engine st (engine.apply st fn arg) i p) in
  (* Applying a retained call wraps the result again, and the immediate
     projection removes that wrapper. Select a visible helper on the image
     while preserving the original function on every fallback. *)
  match fn with
  | Term.VDef (id, spine) | Term.VCall (_, _, Term.VDef (id, spine)) ->
      let select first =
        let args =
          Operands.arguments_of st
            (Term.EApp { Term.operand_raw = arg } :: spine)
        in
        let second =
          if j < 0 then -1 else Fields.pair_field st first spine j q
        in
        Term.enter st;
        Term.tick st;
        if second < 0 then (
          let value = engine.apply_global st first args in
          st.Term.depth <- st.depth - 1;
          finish value)
        else (
          Term.enter st;
          Term.tick st;
          let value = engine.apply_global st second args in
          st.depth <- st.depth - 2;
          value)
      in
      let first = Fields.pair_field st id spine i p in
      if first >= 0 then select first
      else
        let target = Fields.forwarded_pair st id spine in
        let first =
          if target < 0 then -1 else Fields.pair_field st target spine i p
        in
        if first < 0 then ordinary ()
        else (
          Term.enter st;
          Term.tick st;
          let value = select first in
          st.depth <- st.depth - 1;
          value)
  | _ -> ordinary ()

(* A constructor under a few transports is worth projecting now. Keeping
   the record intact there can repeat the whole reduction at each use of
   a field. Inspect only the latest argument and never force a blocker.
   This chooses when to evaluate. Both routes use the same field rule. *)
and constructor_argument st id spine =
  let rec concrete remaining = function
    | Term.VCon _ -> true
    | Term.VDef (op, [ Term.EApp base; Term.EApp _; Term.EApp _; Term.EApp _ ])
    | Term.VBlocked
        (op, [ Term.EApp base; Term.EApp _; Term.EApp _; Term.EApp _ ], _)
      when op = id && remaining > 0 ->
        let base = Operands.force_operand st base in
        Term.tick st;
        concrete (remaining - 1) base
    | _ -> false
  in
  match spine with
  | Term.EApp argument :: _ ->
      let argument = Operands.force_operand st argument in
      concrete 8 argument
  | _ -> false

(* The trX clause for a cast of transported reflexivity moves the
   input in the starting fiber and then along the corrected index.
   A direct field of a fixed parameterless datatype is unchanged by
   both moves. Never expose the rest of the record or the proof. *)
and project_identity_cast (engine : Operands.engine) st fn prefix con family
    motive arg projection =
  let data = (Term.constructor_info st con).Term.datatype in
  let info = Term.datatype_info st data in
  let cast () =
    match IdentityIndex.identity_split engine st data fn with
    | Some
        {
          slot;
          start;
          carrier = `Term _;
          codomain =
            Term.Pi
              ( b,
                Term.App (Term.Var 3, Term.Var 2),
                Term.App (Term.Var 4, Term.Var 2) );
          result = _;
          branch = Term.Bind (Term.Body (Term.Var 0));
        } ->
        slot = prefix + 3
        && start = slot - 2
        && not (b.Term.erased || b.irrelevant)
    | _ -> false
  in
  let fixed_parameters () =
    let #(size, line) = engine.open_record_line st family in
    match line with
    | Term.VDef (d, [ Term.EApp _; Term.EApp x; Term.EApp a; Term.EApp l ])
      when d = data ->
        let x = Operands.force_operand st x in
        let a = Operands.force_operand st a in
        let l = Operands.force_operand st l in
        not
          (Readback.mentions_parent engine st size l
          || Readback.mentions_parent engine st size a
          || Readback.mentions_parent engine st size x)
    | _ -> false
  in
  let constant = function
    | Term.EApp ty -> (
        match Operands.force_operand st ty with
        | Term.VDef (ty, []) when ty >= 0 -> (
            let d = Term.global st ty in
            match (d.Term.definition, d.type_value) with
            | ( Term.Datatype
                  {
                    parameters = 0;
                    indices = 0;
                    record = false;
                    defined = true;
                    _;
                  },
                Term.VSort (Term.VUniverse _) ) ->
                not d.sealed
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  let direct head params =
    match (Term.global st head).Term.definition with
    | Term.Datatype entry
      when entry.Term.defined && entry.record && entry.eta
           && Array.length entry.transport_parameters > 0
           && Array.length entry.projections > 0
           && entry.projections.(0) = projection
           && entry.parameters <= 32
           && List.compare_length_with params entry.parameters = 0
           && List.for_all (function Term.EApp _ -> true | _ -> false) params
      -> (
        match entry.transport_parameters.(0) with
        | Term.Type_parameter pos when pos >= 0 && pos < entry.parameters ->
            constant (List.nth params (entry.parameters - pos - 1))
        | _ -> false)
    | _ -> false
  in
  if
    info.defined && (not info.record) && info.indices = 1 && info.parameters = 3
    && (not (Term.global st data).Term.sealed)
    && (not (Term.global st con).Term.sealed)
    && Array.length info.constructors = 1
    && info.constructors.(0) = con
    && Identity.identity_family st data con
    && cast () && fixed_parameters ()
  then
    let #(_, record) = engine.open_record_line st motive in
    match record with
    | Term.VDef (head, params)
      when head >= 0
           && (not (Term.global st head).Term.sealed)
           && direct head params ->
        This (project engine st arg 0 projection)
    | _ -> Null
  else Null

and project (engine : Operands.engine) st record field projection =
  match record with
  | Term.VField_transport (id, spine)
    when st.Term.call_inference = Term.Unique
         && st.operand_capture = None
         && (not (Operands.rewriting_active st))
         && not (constructor_argument st id spine) ->
      Term.VField_transport (id, Term.EProj (field, projection) :: spine)
  | Term.VField_transport (id, spine) ->
      project engine st
        (Application.force_field_transport engine st id spine)
        field projection
  | Term.VCall (_, _, result) -> project engine st result field projection
  | Term.VPending _ ->
      project engine st (engine.force st record) field projection
  | Term.VCon (_, fields) ->
      Operands.force_operand st
        (Term.field_at fields (List.length fields - 1 - field))
  | Term.VRigid (level, spine) ->
      Term.VRigid (level, Term.EProj (field, projection) :: spine)
  | Term.VDef
      ( id,
        (( [
             Term.EProj _;
             Term.EProj _;
             Term.EApp base;
             Term.EApp face;
             Term.EApp family;
             Term.EApp _;
           ]
         | [
             Term.EProj _;
             Term.EApp base;
             Term.EApp face;
             Term.EApp family;
             Term.EApp _;
           ]
         | [ Term.EApp base; Term.EApp face; Term.EApp family; Term.EApp _ ] )
         as spine) )
    when match st.globals.(id).Term.definition with
         | Term.Primitive (Term.Kan (Term.Transport, _)) -> true
         | _ -> false ->
      transported_field engine st id spine family face base field projection
  | Term.VDef
      ( id,
        ([
           Term.EApp base;
           Term.EApp sides;
           Term.EApp face;
           Term.EApp carrier;
           Term.EApp _;
         ] as spine) )
    when id >= 0 && id = st.faces.hcomp && st.operand_capture = None
         && not (Operands.rewriting_active st) ->
      composed_field engine st id spine carrier face sides base field projection
  | Term.VDef (id, spine) ->
      let stuck = Term.VDef (id, Term.EProj (field, projection) :: spine) in
      rewrite_projection engine st record projection stuck
  | Term.VFlex _ | Term.VBlocked _ -> (
      match engine.force st record with
      | Term.VFlex (meta, spine) ->
          Term.VFlex (meta, Term.EProj (field, projection) :: spine)
      | Term.VBlocked (id, spine, blocker) as blocked ->
          blocked_field engine st blocked id spine blocker field projection
      | reduced -> project engine st reduced field projection)
  | _ -> raise (Term.Internal "projected a value that is not a record")

and transported_field (engine : Operands.engine) st id spine family face base
    field projection =
  let base = Operands.force_operand st base in
  let face = Operands.force_operand st face in
  let family = Operands.force_operand st family in
  Term.enter st;
  let result =
    TransportedFields.project_transport engine st ~defer:true id spine family
      face base field projection
  in
  st.depth <- st.depth - 1;
  result

(* Project a composition of records through its component. *)
and composed_field (engine : Operands.engine) st id spine carrier face sides
    base field projection =
  match engine.force st (Operands.force_operand st carrier) with
  | Term.VDef (head, parameters)
    when head >= 0 && not st.globals.(head).Term.sealed ->
      let base = Operands.force_operand st base in
      let sides = Operands.force_operand st sides in
      let face = Operands.force_operand st face in
      Term.enter st;
      let result =
        Compositions.project_composition engine st id spine head parameters face
          sides base field projection
      in
      st.depth <- st.depth - 1;
      result
  | _ -> Term.VDef (id, Term.EProj (field, projection) :: spine)

(* An identity eliminator applied to a cast can project its result first. *)
and cast_field (engine : Operands.engine) st id spine field projection =
  match spine with
  | Term.EApp arg
    :: Term.EApp cast
    :: Term.EApp _ :: Term.EApp _
    :: Term.EApp motive
    :: prefix
    when id >= 0 && field = 0 -> (
      match Operands.observed st (Operands.force_operand st cast) with
      | Term.VDef
          ( transport,
            [
              Term.EApp { Term.operand_raw = Term.VCon (con, []) };
              Term.EApp face;
              Term.EApp family;
              Term.EApp _;
            ] )
        when let face = Operands.force_operand st face in
             transport >= 0
             && transport = st.faces.transport
             && (match (Term.global st transport).Term.definition with
                | Term.Primitive (Term.Kan (Term.Transport, names)) ->
                    Interval.path_transport_ready st names
                | _ -> false)
             && st.operand_capture = None
             && (not (Operands.rewriting_active st))
             && List.compare_length_with prefix 32 <= 0
             && List.for_all
                  (function Term.EApp _ -> true | _ -> false)
                  prefix
             && Interval.interval_endpoint st (engine.force st face)
                = Some Term.Interval_zero ->
          let arg = Operands.force_operand st arg in
          let family = Operands.force_operand st family in
          let motive = Operands.force_operand st motive in
          Term.enter st;
          let result =
            project_identity_cast engine st id (List.length prefix) con family
              motive arg projection
          in
          st.depth <- st.depth - 1;
          result
      | _ -> Null)
  | _ -> Null

(* Only a rigid blocker is final. A call waiting on anything else can still
   reduce, so none of the rules for a neutral call apply. *)
and blocked_field (engine : Operands.engine) st blocked id spine blocker field
    projection =
  let image =
    if blocker <> Term.rigid then Null
    else
      match cast_field engine st id spine field projection with
      | This _ as value -> value
      | Null -> (
          match project_split engine st id spine field projection with
          | This _ as value -> value
          | Null -> (
              match project_copattern engine st id spine field with
              | Some value -> This value
              | None -> Null))
  in
  match image with
  | This value -> value
  | Null ->
      let stuck =
        Term.VBlocked (id, Term.EProj (field, projection) :: spine, blocker)
      in
      rewrite_projection engine st blocked projection stuck

(* A projected recursor can take parameters before the argument
   that splits. Its application spine lists the latest argument first,
   in the same order as the environment at the split. *)
and project_split (engine : Operands.engine) st id spine field projection =
  match spine with
  | Term.EApp operand :: prefix when id >= 0 && st.Term.operand_capture = None
    -> (
      let raw = Operands.force_operand st operand in
      let box = match raw with Term.VCall (_, _, v) -> v | _ -> raw in
      match box with
      | Term.VDef
          ( comp,
            [
              Term.EApp base;
              Term.EApp sides;
              Term.EApp face;
              Term.EApp carrier;
              Term.EApp _;
            ] )
        when comp >= 0 && comp = st.faces.hcomp
             && List.compare_length_with prefix 32 <= 0 -> (
          let rec collect count = function
            | Term.EApp cell :: rest -> (
                match collect (count + 1) rest with
                | #(slot, This cells) -> #(slot, This (cell :: cells))
                | _ -> #(0, Null))
            | [] -> #(count, This [])
            | _ -> #(0, Null)
          in
          let #(slot, env) = collect 0 prefix in
          match (engine.force st (Operands.force_operand st carrier), env) with
          | Term.VDef (data, _), This env when data >= 0 ->
              Term.enter st;
              let result =
                SplitCompositions.split_composition engine st id data comp
                  (Operands.force_operand st face)
                  (Operands.force_operand st sides)
                  (Operands.force_operand st base)
                  [] slot
                  (if slot = 0 then [] else operand :: env)
                  (Some (field, projection))
              in
              st.depth <- st.depth - 1;
              result
          | _ -> Null)
      | _ -> Null)
  | _ -> Null

and rewrite_projection engine st record projection stuck =
  if not (Operands.rewriting_active st) then stuck
  else
    match Term.rewrite_rules_for st projection with
    | [] -> stuck
    | rules ->
        ReductionRules.try_rewrite engine st [ record ] 1 stuck Term.rigid rules

(* A definition by copatterns applied to all of its arguments is stuck until
   it is projected; the projection runs the function of that field. *)
and project_copattern (engine : Operands.engine) st id spine field =
  match st.Term.globals.(id).Term.definition with
  | Term.Function { Term.tree = Some tree; _ } -> (
      let rec reach tree = function
        | [] -> (
            match tree with
            | Term.Copattern { fields; _ } -> Some fields
            | _ -> None)
        | Term.EApp _ :: rest -> (
            match tree with Term.Bind tree -> reach tree rest | _ -> None)
        | Term.EProj _ :: _ -> None
      in
      match reach tree (List.rev spine) with
      | Some fields when field < Iarray.length fields ->
          Term.tick st;
          let auxiliary = Iarray.get fields field in
          if auxiliary = Term.erased then Some (Term.VDef (Term.erased, []))
          else
            Some
              (engine.apply_global st auxiliary
                 (Operands.arguments_of st spine))
      | _ -> None)
  | _ -> None
