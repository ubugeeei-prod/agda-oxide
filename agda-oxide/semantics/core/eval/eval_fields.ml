module Function = Eval_function
module Limits = Eval_limits
module Operands = Eval_operands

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

(* Within one evaluation the stuck transport and its projections often
   open the same record family. Reuse only the opened type. Each field
   must still pass the record, telescope and dependency checks below. *)
let remember_line st family size line =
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

let open_record_line (engine : Operands.engine) st family =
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
