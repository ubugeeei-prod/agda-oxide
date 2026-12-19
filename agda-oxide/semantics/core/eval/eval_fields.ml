module Function = Eval_function
module Interval = Eval_interval
module Limits = Eval_limits
module Operands = Eval_operands
module Readback = Eval_readback

(* A path elimination supplies its level, family and two endpoints before
   the path and the point. Recognizing the syntax never forces an operand. *)
let[@inline always] path_prefix st prefix =
  match Term.spine4 prefix with
  | Term.Applied4 (Term.Def id, _, _, _, _) ->
      id >= 0 && id = st.Term.faces.path_elim
  | _ -> false

let[@inline always] path_application st = function
  | Term.App (Term.App (prefix, _path), _point) -> path_prefix st prefix
  | _ -> false

let captured_eliminator st prefix =
  let id = st.Term.faces.path_elim in
  path_prefix st prefix && id < st.global_count && st.operand_capture = None
  && (not (Operands.rewriting_active st))
  && (not st.globals.(id).Term.sealed)
  && st.globals.(id).Term.definition = Term.Primitive Term.Path_apply

(* Only a fresh interior point permits ignoring the endpoint terms.
   Keep the original application in any stuck spine. *)
let captured_path st env = function
  | Term.App (Term.App (prefix, Term.Var slot), Term.Var 0)
    when slot > 0 && slot <= 32 && captured_eliminator st prefix ->
      This (Operands.read_cell st env (slot - 1))
  | _ -> Null

let interior_family st family =
  match family with
  | Term.VLam (_, c) -> (
      match captured_path st c.env c.body with
      | This (Term.VLam _ as path) -> path
      | _ -> family)
  | _ -> family

let constant_line value =
  Term.VLam
    ( Term.explicit "i",
      { Term.env = [ { Term.operand_raw = value } ]; body = Term.Var 1 } )

(* A checked record type exposes its parameters in application order.
   Bound the syntax walk before using the head or selecting a prefix. *)
let rec record_head st arity = function
  | Term.App (fn, _) when arity < 32 -> record_head st (arity + 1) fn
  | Term.Def id when Function.applied_record st id arity -> id
  | _ -> -1

(* An applied record has no head reduction for transport. Follow only
   plain binders up to the fresh point, without inspecting any operand.
   A projection can still demand the original family. *)
let applied_record_family st family =
  let rec bind st remaining spine tree =
    match (spine, tree) with
    | [], Term.Bind (Term.Body body) -> record_head st 0 body >= 0
    | Term.EApp _ :: rest, Term.Bind subtree when remaining > 0 ->
        bind st (remaining - 1) rest subtree
    | _ -> false
  in
  match family with
  | Term.VLam (_, { Term.env = [ cell ]; body = Term.Var 1 }) -> (
      (* [record_head] rejects the body [Var 1]. *)
      match Operands.force_operand st cell with
      | Term.VDef (id, spine) -> Function.record_spine st id 32 spine
      | _ -> false)
  | Term.VLam (_, closure) -> record_head st 0 closure.body >= 0
  | Term.VDef (id, spine) when id >= 0 && id < st.global_count -> (
      let global = st.globals.(id) in
      match global.Term.definition with
      | Term.Function { Term.tree = Some tree; Term.builtin = None; _ }
        when not global.sealed ->
          bind st 31 spine tree
      | _ -> false)
  | _ -> false

(* A named family may be partially applied. Only cross plain binders.
   A split on the final argument needs its actual filler even if every
   leaf has a closed body. *)
let constant_family st id spine =
  let rec ignores tree spine =
    Term.tick st;
    match (spine, tree) with
    | [], Term.Bind (Term.Body body) -> not (Term.free_in 0 body)
    | Term.EApp _ :: rest, Term.Bind subtree -> ignores subtree rest
    | _ -> false
  in
  id >= 0 && id < st.Term.global_count && st.operand_capture = None
  && (not (Operands.rewriting_active st))
  &&
  let global = st.globals.(id) in
  match global.Term.definition with
  | Term.Function { tree = Some tree; builtin = None; _ } when not global.sealed
    ->
      ignores tree spine
  | _ -> false

(* Select a generated eta field only while its source and both helpers
   are visible. The helper takes the same arguments as the producer. *)
let pair_field st id spine field projection =
  let rec saturated remaining = function
    | [] -> remaining = 1
    | Term.EApp _ :: tail when remaining > 1 -> saturated (remaining - 1) tail
    | _ -> false
  in
  let ready helper =
    let g = st.Term.globals.(helper) in
    (not g.Term.sealed)
    &&
    match g.definition with
    | Term.Function { Term.tree = Some _; Term.builtin = None; _ } -> true
    | _ -> false
  in
  let g = st.globals.(id) in
  match (g.Term.call_plan, g.definition) with
  | ( Term.Pair_call plan,
      Term.Function { Term.tree = Some tree; Term.builtin = None; _ } )
    when tree == plan.source && (not g.sealed)
         && (field = 0 || field = 1)
         && saturated plan.arity spine -> (
      let owner = st.globals.(plan.record) in
      match owner.Term.definition with
      | Term.Datatype info
        when (not owner.sealed) && info.Term.record && info.defined && info.eta
             && Array.length info.projections = 2
             && info.projections.(field) = projection
             && (not
                   (Term.irrelevant_field info 0 || Term.irrelevant_field info 1))
             && ready plan.first && ready plan.second ->
          if field = 0 then plan.first else plan.second
      | _ -> -1)
  | _ -> -1

(* A projected function can be a wrapper that just forwards all its
   arguments to a pair producer. Match one complete application, with
   the newest binder last. Never follow a second wrapper or a partial
   application. The target still has to pass [pair_field]. *)
let forwarded_pair st id spine =
  let rec arguments index arity = function
    | Term.App (fn, Term.Var i) when i = index && index < arity ->
        arguments (index + 1) arity fn
    | Term.Def target
      when index = arity && target >= 0 && target < st.Term.global_count ->
        target
    | _ -> -1
  in
  let rec parameters count tree supplied =
    match (tree, supplied) with
    | Term.Bind rest, Term.EApp _ :: tail when count < 31 ->
        parameters (count + 1) rest tail
    | Term.Bind (Term.Body body), [] -> arguments 0 (count + 1) body
    | _ -> -1
  in
  let g = st.globals.(id) in
  match g.Term.definition with
  | Term.Function { Term.tree = Some tree; Term.builtin = None; _ }
    when not g.sealed ->
      parameters 0 tree spine
  | _ -> -1

(* The caller has supplied a record immediately after the parameters
   of a projection. Validate the field plan before evaluating any part
   of the body. Stop at the same arity limit as [compile_call]. *)
let rec pending_field st count = function
  | Term.App (fn, _) when count < 31 -> pending_field st (count + 1) fn
  | Term.Def id when id >= 0 && id < st.Term.global_count -> (
      let global = st.globals.(id) in
      match (global.Term.call_plan, global.definition) with
      | ( (Term.Field_call plan as call),
          Term.Function
            { Term.tree = Some (Term.Bind tree); Term.builtin = None; _ } )
        when count = plan.remaining_binders
             && tree == plan.after_first && not global.sealed ->
          call
      | _ -> Term.Ordinary_call)
  | _ -> Term.Ordinary_call

(* When the last binder is the point and the body returns its immediate
   predecessor, the partial function is a constant path. Only accept
   plain applications and binders, including the point in the arity cap. *)
let rec constant_path remaining spine tree =
  match (spine, tree) with
  | [], Term.Bind (Term.Body (Term.Var 1)) -> true
  | Term.EApp _ :: tail, Term.Bind next when remaining > 0 ->
      constant_path (remaining - 1) tail next
  | _ -> false

(* Project the captured pair before computing a fresh bound. The field
   plan reads only its receiver. Neither the implicit parameters nor the
   other component can contribute a variable to the selected line. *)
let projected_family st family =
  match family with
  | Term.VLam (_, { Term.env; body = Term.App (parameters, receiver) })
    when st.Term.call_inference = Term.Unique -> (
      match captured_path st env receiver with
      | This (Term.VDef (id, (Term.EApp pair :: _ as spine)))
        when id >= 0 && id < st.global_count && not st.globals.(id).sealed -> (
          match Operands.force_operand st pair with
          | Term.VCon (_, [ snd; fst ]) -> (
              let snd = Operands.force_operand st snd in
              let fst = Operands.force_operand st fst in
              match st.globals.(id).definition with
              | Term.Function { tree = Some tree; builtin = None; _ }
                when constant_path 31 spine tree -> (
                  match pending_field st 0 parameters with
                  | Term.Field_call { field = 0; _ } -> constant_line fst
                  | Term.Field_call { field = 1; _ } -> constant_line snd
                  | _ -> family)
              | _ -> family)
          | _ -> family)
      | _ -> family)
  | _ -> family

(* Only the preceding parameters determine the universe of this type.
   The visible record head bounds the prefix. Under i, slot zero is
   the point and an outer variable n reads slot n-1 of the environment. *)
let parameter_level (engine : Operands.engine) st env prefix =
  let rec apply = function
    | Term.Def head -> This st.Term.globals.(head).type_value
    | Term.App (fn, Term.Var slot) when slot > 0 -> (
        match apply fn with
        | Null -> Null
        | This ty -> (
            Term.tick st;
            match engine.force st ty with
            | Term.VPi (_, _, b) ->
                This
                  (engine.instantiate st b
                     (Operands.read_cell st env (slot - 1)))
            | _ -> Null))
    | _ -> Null
  in
  match apply prefix with
  | Null -> Null
  | This ty -> (
      Term.tick st;
      match engine.force st ty with
      | Term.VPi (_, domain, _) -> (
          match engine.force st domain with
          | Term.VSort (Term.VUniverse level) -> This level
          | _ -> Null)
      | _ -> Null)

(* If the field type is itself a record, the selected parameter
   already describes the line under i. Keep its shared environment
   and skip opening the outer record and closing the inner one over
   fresh captures. Extra projections still need the parent below. *)
let project_parameter (engine : Operands.engine) st id family face base field
    projection =
  match family with
  | Term.VLam (_, c)
    when Eval_deferred.demand_enabled st
         && Operands.Identity_environment.is_shared c.env ->
      let rec select right = function
        | Term.App (fn, _) when right > 0 -> select (right - 1) fn
        | Term.App (fn, body) when right = 0 && record_head st 0 body >= 0 -> (
            match parameter_level engine st c.env fn with
            | Null -> Null
            | This level ->
                let size = Limits.transport_bound engine st family in
                let arg = engine.project st base field projection in
                Term.charge st size;
                let height =
                  Function.abstract_line ~quote:Readback.quote_line engine st
                    size level
                in
                let line =
                  Term.VLam (Term.explicit "i", { c with Term.body })
                in
                This (engine.apply_global st id [ height; line; face; arg ]))
        | _ -> Null
      in
      let head = record_head st 0 c.body in
      if head < 0 then Null
      else
        let info = Term.datatype_info st head in
        if
          info.eta && field >= 0
          && field < Array.length info.transport_parameters
          && info.projections.(field) = projection
        then
          match info.transport_parameters.(field) with
          | Term.Type_parameter position when position >= 0 ->
              select (info.parameters - position - 1) c.body
          | _ -> Null
        else Null
  | _ -> Null

(* Within one evaluation the stuck transport and its projections often
   open the same record family. Reuse only the opened type. Each field
   must still pass the record, telescope and dependency checks below. *)
let rec remember_line st family size line =
  let cache = st.Term.scope in
  match line with
  | Term.VDef (head, _) when Limits.can_reuse_opening st -> (
      match st.globals.(head).Term.definition with
      | Term.Datatype { Term.record = true; _ } ->
          let index = cache.Term.line_count mod Array.length cache.lines in
          cache.lines.(index) <- Some (family, size, line);
          cache.line_count <- cache.line_count + 1
      | _ -> ())
  | _ -> ()

and open_record_line (engine : Operands.engine) st family =
  let open_line () =
    let size = Limits.transport_bound engine st family in
    let line =
      engine.force st (engine.apply st family (Term.VRigid (size, [])))
    in
    remember_line st family size line;
    #(size, line)
  in
  let cache = st.Term.scope in
  if Limits.can_reuse_opening st then
    let rec find i =
      if i < 0 then open_line ()
      else
        match cache.Term.lines.(i) with
        | Some (original, size, line) when original == family ->
            Term.tick st;
            #(size, line)
        | _ -> find (i - 1)
    in
    find (min (Array.length cache.lines) cache.line_count - 1)
  else open_line ()

(* Transport the second component of a dependent pair at empty extent.
   At i its type is B i (transp (λ j → A (i ∧ j)) (~ i) a).
   Close the three open lines before capturing the base. Its free
   variables need not be among those of the type family. *)
and transport_second (engine : Operands.engine) st id (names : Term.kan_names)
    size face la a lb b first second =
  Term.charge st size;
  let env = Operands.Identity_environment.make size in
  let ordinary value =
    Term.VLam
      ( Term.explicit "i",
        { Term.env; Term.body = Readback.quote_line engine st (size + 1) value }
      )
  in
  let line = Function.close_dependent_line engine st size ordinary in
  let point =
    Term.App
      (Term.App (Term.Def names.Term.endpoints.min, Term.Var 1), Term.Var 0)
  in
  let along index =
    Term.Lam (Term.explicit "j", Term.App (Term.Var index, point))
  in
  let filler =
    List.fold_left
      (fun f x -> Term.App (f, x))
      (Term.Def id)
      [
        along 2;
        along 3;
        Term.App (Term.Def names.negation, Term.Var 0);
        Term.Var 4;
      ]
  in
  let family =
    Term.VLam
      ( Term.explicit "i",
        {
          Term.env =
            [
              { Term.operand_raw = line la };
              { Term.operand_raw = line a };
              { Term.operand_raw = line b };
              { Term.operand_raw = first };
            ];
          Term.body = Term.App (Term.App (Term.Var 3, Term.Var 0), filler);
        } )
  in
  engine.apply_global st id [ line lb; family; face; second ]

(* A field type can be a parameter or a family applied to an earlier
   projection. When both the family and its universe ignore that
   projection, transport needs no filler for the earlier field. *)
and project_transport (engine : Operands.engine) st ~defer id spine family face
    base field projection =
  Limits.with_line_bounds st (fun () ->
      let direct =
        match spine with
        | Term.EProj _ :: _ -> Null
        | _ -> project_parameter engine st id family face base field projection
      in
      match direct with
      | This result -> result
      | Null ->
          project_transport_line engine st ~defer id spine family face base
            field projection)

and project_transport_line (engine : Operands.engine) st ~defer id spine family
    face base field projection =
  let parents =
    match spine with
    | Term.EProj (j, q) :: Term.EProj (i, p) :: _ -> [ (i, p); (j, q) ]
    | Term.EProj (i, p) :: _ -> [ (i, p) ]
    | _ -> []
  in
  let stuck () = Term.VDef (id, Term.EProj (field, projection) :: spine) in
  let #(size, record) = open_record_line engine st family in
  let move type_ arg =
    match engine.force st type_ with
    | Term.VSort (Term.VUniverse level) ->
        let base =
          List.fold_left
            (fun base (i, p) -> engine.project st base i p)
            base parents
        in
        Function.transport_field engine st id size face level arg
          { Term.operand_raw = engine.project st base field projection }
    | _ -> stuck ()
  in
  let dependent first a codomain arg =
    match (first, st.Term.globals.(id).Term.definition) with
    | Some (fst, level, args), Term.Primitive (Term.Kan (Term.Transport, names))
      when names.Term.negation >= 0 && names.endpoints.min >= 0
           && st.operand_capture = None
           && (not (Operands.rewriting_active st))
           && Interval.interval_endpoint st (engine.force st face)
              = Some Term.Interval_zero -> (
        match
          engine.force st
            (engine.instantiate st codomain (Term.VDef (Term.erased, [])))
        with
        | Term.VSort (Term.VUniverse lb) ->
            Term.charge st (List.length args);
            let la =
              engine.eval st
                (List.rev_map (fun value -> { Term.operand_raw = value }) args)
                level
            in
            transport_second engine st id names size face la a lb arg
              (engine.project st base 0 fst)
              (engine.project st base field projection)
        | _ -> stuck ())
    | _ -> stuck ()
  in
  let rec follow first remaining type_ args =
    Term.tick st;
    match (engine.force st type_, args) with
    | Term.VPi (_, domain, _), arg :: _ when remaining = 0 -> (
        match engine.force st domain with
        | Term.VPi (_, a, codomain) when not (Term.free_in 0 codomain.Term.body)
          -> (
            match engine.force st arg with
            | Term.VLam (_, body) when not (Term.free_in 0 body.Term.body) ->
                let unused = Term.VDef (Term.erased, []) in
                move
                  (engine.instantiate st codomain unused)
                  (engine.instantiate st body unused)
            | Term.VDef (head, args) when constant_family st head args ->
                let unused = Term.VDef (Term.erased, []) in
                move
                  (engine.instantiate st codomain unused)
                  (engine.apply st arg unused)
            | _ -> dependent first a codomain arg)
        | domain -> move domain arg)
    | Term.VPi (_, _, closure), arg :: rest ->
        follow first (remaining - 1) (engine.instantiate st closure arg) rest
    | _ -> stuck ()
  in
  (* Instantiate each parent on the corresponding projection of one
     fresh record. The final domain and universe must omit that record. *)
  let descend receiver record (index, outer) =
    match record with
    | Term.VDef (head, params)
      when head >= 0 && not st.globals.(head).Term.sealed -> (
        match st.globals.(head).Term.definition with
        | Term.Datatype info
          when info.Term.record && info.defined
               && index < Array.length info.transport_parameters
               && (info.eta
                  ||
                  match info.transport_parameters.(index) with
                  | Term.Copattern_field _ | Term.Copattern_filler -> true
                  | _ -> false)
               && info.projections.(index) = outer
               && List.compare_length_with params info.parameters = 0
               && List.for_all
                    (function Term.EApp _ -> true | _ -> false)
                    params ->
            let rec instantiate_args t = function
              | [] -> engine.force st t
              | a :: rest -> (
                  Term.tick st;
                  match engine.force st t with
                  | Term.VPi (_, _, c) ->
                      instantiate_args (engine.instantiate st c a) rest
                  | _ -> Term.VDef (Term.erased, []))
            in
            instantiate_args st.globals.(outer).Term.type_value
              (Operands.arguments_of st params @ [ receiver ])
        | _ -> Term.VDef (Term.erased, []))
    | _ -> Term.VDef (Term.erased, [])
  in
  let target =
    let receiver = Term.VRigid (size + 1, []) in
    match parents with
    | [] -> record
    | [ p ] -> descend receiver record p
    | [ ((i, p) as first); second ] ->
        let middle = descend receiver record first in
        descend (Term.VRigid (size + 1, [ Term.EProj (i, p) ])) middle second
    | _ -> assert false
  in
  match target with
  | Term.VDef (head, parameters)
    when head >= 0 && not st.globals.(head).Term.sealed -> (
      match st.globals.(head).Term.definition with
      | Term.Datatype info
        when info.Term.record && info.defined
             && field < Array.length info.transport_parameters
             && (info.eta
                ||
                match info.transport_parameters.(field) with
                | Term.Copattern_field _ -> true
                | _ -> false)
             && info.transport_parameters.(field) <> Term.Needs_filler
             && info.projections.(field) = projection
             && List.compare_length_with parameters info.parameters = 0
             && List.for_all
                  (function Term.EApp _ -> true | _ -> false)
                  parameters -> (
          match info.transport_parameters.(field) with
          | Term.Needs_filler | Term.Copattern_filler -> stuck ()
          | (Term.Family_parameter _ | Term.Type_parameter _) when parents <> []
            ->
              stuck ()
          | Term.Family_parameter { position; first_level } ->
              let args = Operands.arguments_of st parameters in
              let first = Some (info.projections.(0), first_level, args) in
              follow first position st.globals.(head).Term.type_value args
          | Term.Type_parameter position ->
              follow None position st.globals.(head).Term.type_value
                (Operands.arguments_of st parameters)
          | Term.Copattern_field { domain = Term.Pi _; _ }
            when defer && parents = []
                 && st.call_inference = Term.Unique
                 && st.operand_capture = None
                 && not (Operands.rewriting_active st) ->
              Term.VField_transport (id, Term.EProj (field, projection) :: spine)
          | Term.Independent_field { level; domain }
          | Term.Copattern_field { level; domain } ->
              Term.charge st info.parameters;
              let env =
                { Term.operand_raw = Term.VDef (Term.erased, []) }
                :: List.map
                     (function
                       | Term.EApp arg -> arg
                       | _ -> raise (Term.Internal "record argument"))
                     parameters
              in

              let level, domain =
                (engine.eval st env level, engine.eval st env domain)
              in
              if
                parents <> []
                && (Readback.mentions_parent engine st (size + 1) level
                   || Readback.mentions_parent engine st (size + 1) domain)
              then stuck ()
              else move (Term.VSort (Term.VUniverse level)) domain)
      | _ -> stuck ())
  | _ -> stuck ()
