module Values = Reflection_values
module Terms = Reflected_terms
module Declarations = Reflection_declarations
module Queries = Reflection_queries
module ReflectedData = Reflection_datatypes
module Domains = Reflection_domains

(* The TC operations that run no other computation. The interpreter handles
   those that take a computation or resume their caller. *)

let is_unknown (r : Tc_run.t) term =
  match Values.view r term with
  | Term.VCon (id, []) -> id = r.kit.unknown
  | _ -> false

(* No option or enclosing operation changes how a term is reflected. *)
let plain_speculation (r : Tc_run.t) (ctx : Session.ctx) =
  r.speculating && (not !(r.normalising)) && Tc_run.unrestricted r
  && Tc_run.plain_numbering r && Tc_run.at_origin r ctx

let reflect_operand ?domain (r : Tc_run.t) ctx operand type_ =
  let e = r.e in
  Quotation.reflect_operand ?domain
    ~withhold:(fun value type_ ->
      Session.quote e ctx (Tc_run.withhold r ctx value (lazy type_)))
    e ctx r.kit r.token operand type_

(* The type of a variable without arguments, as its binder wrote it. *)
let variable_type (r : Tc_run.t) (ctx : Session.ctx) index checked type_ sort =
  let e = r.e in
  let position = Values.natural r (Eval.force_operand e.core index) in
  let domain =
    Option.bind (Numbered_variables.variable r ctx position) (fun index ->
        let cell = Context.drop index ctx.env in
        List.assq_opt cell e.parameter_domains)
  in
  match domain with
  | Some operand -> reflect_operand ~domain:true r ctx operand sort
  | None -> Domains.inferred r ctx checked type_ sort

let infer_type (r : Tc_run.t) ctx term =
  let e = r.e in
  let checked, type_ = Queries.inferred r ctx term in
  Excluded_definitions.check_hole r checked;
  (* Rechecking an opaque argument can yield an independent type.
     Only its normal form is requested here. *)
  let normalising = !(r.normalising) && Queries.can_reflect r type_ in
  let sort = lazy (Queries.sort_of r ctx type_) in
  let or_withheld ?inferred_hole = function
    | Some source -> Session.eval e ctx source
    | None -> Tc_run.withhold ?inferred_hole r ctx type_ sort
  in
  let no_arguments spine =
    match Values.view r (Eval.force_operand e.core spine) with
    | Term.VCon (nil, []) -> nil = r.kit.nil
    | _ -> false
  in
  match Values.view r term with
  | Term.VCon (id, _) when id = r.kit.def && not normalising ->
      or_withheld (Domains.signature r ctx checked type_ sort)
  | Term.VCon (id, _) when id = r.kit.meta && not normalising ->
      (* [inferred] has checked that this is a hole from this run. *)
      or_withheld ~inferred_hole:true (Domains.hole r ctx checked type_ sort)
  | Term.VCon (id, [ index; spine ])
    when id = r.kit.var && (not normalising) && r.clause = None
         && r.inserted = [] && no_arguments spine ->
      or_withheld (variable_type r ctx index checked type_ sort)
  | _ -> Trial_telescopes.closed_type r ctx checked type_ sort ~normalising

type evaluation = Normalise | Reduce

let evaluate_term evaluation (r : Tc_run.t) ctx source =
  let e = r.e in
  let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
  (* Both operations infer the reflected expression. Leave
     trailing hidden binders available to the reducer. *)
  let term = Terms.unreflect ~infer:true r ctx source type_ in
  match Excluded_definitions.head r ctx source term type_ with
  | Some head -> head
  | None -> (
      let value = Session.eval e ctx term in
      let normalising = evaluation = Normalise && Queries.can_reflect r value in
      let reduced =
        match evaluation with
        | Reduce -> Reduced_heads.reduce r ctx source term value (lazy type_)
        | Normalise -> None
      in
      match reduced with
      | Some head -> head
      | None -> Queries.quote_value r ctx ~normalising value (lazy type_))

(* A lambda can close over a withheld value that its solved
   metavariables discard. Require a fully representable normal
   form before retaining it. Only expose it on request. *)
let quote_stand_in (r : Tc_run.t) (ctx : Session.ctx) type_ value =
  let e = r.e in
  let reject () =
    Session.unsupported e r.token
      "quoteTC of a value that holds a withheld term"
  in
  (* Read back a pending field or its reduced helper. *)
  let can_read_back () =
    match Eval.force e.core value with
    | Term.VFlex (_, spine) ->
        List.exists (function Term.EProj _ -> true | _ -> false) spine
    | Term.VDef (id, Term.EApp _ :: _) -> Queries.completed_function e.core id
    | _ -> false
  in
  let normal =
    match value with
    | Term.VLam _ ->
        Quotation.reflect_normal_form e ctx r.kit value (lazy type_)
    | _ -> None
  in
  match normal with
  | Some term when !(r.normalising) -> Session.eval e ctx term
  | Some _ -> Tc_run.withhold r ctx value (lazy type_)
  | None ->
      if !(r.normalising) || not (can_read_back ()) then reject ()
      else
        let term = Eval.quote e.core ctx.level value in
        if Quotation.contains_stand_in e.core term then reject ();
        let reduced = Session.eval e ctx term in
        if Queries.mentions_stand_in r reduced then reject ()
        else Tc_run.withhold r ctx reduced (lazy type_)

(* The operand of [computation] retains the value as it was written. *)
let quote_term (r : Tc_run.t) ctx ~computation type_ value =
  if Queries.mentions_stand_in r value then quote_stand_in r ctx type_ value
  else if !(r.normalising) then
    Queries.quote_value r ctx ~normalising:true value (lazy type_)
  else
    let written =
      Option.bind (Eval.captured_operand r.e.core computation) (fun operand ->
          reflect_operand r ctx operand (lazy type_))
    in
    match written with
    | Some term -> Session.eval r.e ctx term
    | None -> Tc_run.withhold r ctx value (lazy type_)

(* Keep the term that [unify] gave a hole, for [quoteTerm]. *)
let remember (r : Tc_run.t) ctx hole term =
  match Term.spine_view [] hole with
  | Term.Meta meta, _ -> (
      match Session.Generated.find_opt meta !(r.holes) with
      | Some (written, _, _, _) when written == hole ->
          r.e.unquoted <-
            (meta, (hole, term, ctx.Context.level))
            :: List.remove_assoc meta r.e.unquoted
      | _ -> ())
  | _ -> ()

(* The steps for computing a proof that a tactic built. A solver can give a
   call that takes millions, although later checks only need its type. *)
let proof_steps = 65_536

(* Record a hole just filled with a call of its type. *)
let record_typed (r : Tc_run.t) hole ~first =
  let core = r.e.Session.core in
  match hole with
  | Term.VFlex (meta, _) ->
      Option.iter
        (fun solution ->
          let limit = Term.meta_count core in
          r.typed := (meta, solution, first, limit) :: !(r.typed))
        core.metas.(meta).Term.solution
  | _ -> ()

(* Compare two checked terms of [type_]. A proof that takes too long to
   compute stays a call, and an open hole receives it by its name. Data is
   always computed, since later reductions read it. Decision 3862. *)
let equate (r : Tc_run.t) (ctx : Session.ctx) type_ ~first left right =
  let e = r.e in
  let core = e.Session.core in
  (* Ordinary inference keeps few calls, and computes such a proof again each
     time a reduction reads it. *)
  let is_proof =
    (core.call_inference = Term.Lossy || core.faces.path >= 0)
    && (Option.is_some (Session.path_type e type_)
       ||
       match Eval.force core type_ with
       | Term.VDef (id, _) -> Session.builtin e "EQUALITY" = Some id
       | _ -> false)
  in
  let compute term =
    let value = Session.eval e ctx term in
    if is_proof then ignore (Eval.force core value);
    value
  in
  let computed term =
    if is_proof then Session.within_steps core proof_steps compute term
    else This (compute term)
  in
  let assign hole call =
    let assigned = Unify.Metavariables.assign_call core ctx.level hole call in
    if assigned then record_typed r hole ~first;
    assigned
  in
  match (computed left, computed right) with
  | This left, This right -> Unify.equate core ctx.level left right
  | first_value, second_value ->
      Eval.without_operand_capture core (fun () ->
          let value term = function
            | This value -> value
            | Null -> Eval.delay_call core ctx.env term
          in
          let left = value left first_value in
          let right = value right second_value in
          if not (assign left right || assign right left) then
            Unify.equate core ctx.level left right)

(* Check both sides at a common type. A projected lambda needs the
   record type supplied by the hole on the right. *)
let unify (r : Tc_run.t) ctx left right =
  let e = r.e in
  let first = Term.meta_count e.core in
  let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
  let left, right =
    match Eval.force e.Session.core left with
    | Term.VCon (id, _)
      when id = Lazy.force r.pattern_lambda
           &&
           match Eval.force e.core right with
           | Term.VCon (tag, _) -> tag = r.kit.meta
           | _ -> false ->
        let right = Terms.unreflect r ctx right type_ in
        (Terms.unreflect r ctx left type_, right)
    | _ ->
        let left = Terms.unreflect r ctx left type_ in
        (left, Terms.unreflect r ctx right type_)
  in
  Excluded_definitions.check_hole ~unifying:(ctx.level, right) r left;
  (try equate r ctx type_ ~first left right
   with Term.Mismatch ->
     raise
       (Tc_run.Failed
          (Session.show e ctx (Session.eval e ctx left)
          ^ " != "
          ^ Session.show e ctx (Session.eval e ctx right))));
  if r.speculating then Trial_holes.index_alias r ctx first left right;
  remember r ctx left right;
  remember r ctx right left

(* Checked syntax stays available as the operand of the value. *)
let unquote_term (r : Tc_run.t) (ctx : Session.ctx) type_ term =
  let has_syntax = Queries.can_reflect r term in
  let body = Terms.unreflect r ctx term type_ in
  Restricted_clauses.check_operand r type_ body;
  let value = Session.eval r.e ctx body in
  if has_syntax then
    Tc_run.With_operand (value, { Term.env = ctx.env; Term.body })
  else Tc_run.Evaluated value

(* Agda's checkpoint is read when resuming a blocked computation.
   Blocking is still refused here. On a completed run the current
   solutions stay live and catchTC keeps its own rollback point. *)
let commit (r : Tc_run.t) =
  if Lazy.is_val r.generation && (Lazy.force r.generation).dirty then
    raise Tc_run.Commit_after_definition

let excluded_definitions r ctx =
  let names = Excluded_definitions.names r ctx in
  Term.VCon
    ( Values.sigma_pair r,
      [
        { Term.operand_raw = names };
        { Term.operand_raw = Queries.bool_value r false };
      ] )

let fresh_name (r : Tc_run.t) text =
  let generation = Declarations.generating r "freshName" in
  let id = Declarations.reserve r.e (Values.text_of r text) in
  Hashtbl.replace generation.reserved id None;
  Term.VLit (Term.Name (Term.Defined_name id))

(* The value of an operation, or [None] when it is not one of these. *)
let perform (r : Tc_run.t) ctx ~computation operation arguments =
  let e = r.e in
  let unit () = Some (Term.VCon (r.unit, [])) in
  match (operation, arguments) with
  | "AGDATCMUNIFY", [ left; right ] ->
      unify r ctx left right;
      if !(r.catching) > 0 then Failing_branches.settle e.core;
      unit ()
  | "AGDATCMTYPEERROR", [ _; _; parts ] ->
      raise (Tc_run.Failed (Tc_messages.error r ctx parts))
  | "AGDATCMFORMATERRORPARTS", [ parts ] ->
      Some (Tc_messages.formatted r ctx parts)
  | "AGDATCMDEBUGPRINT", [ key; level; parts ] ->
      Tc_messages.debug_print r ctx key level parts;
      unit ()
  (* Queries *)
  | "AGDATCMGETCONTEXT", [] ->
      Some (Session.eval e ctx (Reflected_context.context r ctx))
  | "AGDATCMINFERTYPE", [ term ]
    when plain_speculation r ctx && is_unknown r term ->
      Some (Trial_holes.inferred_unknown r ctx term)
  | "AGDATCMINFERTYPE", [ term ] -> Some (infer_type r ctx term)
  | "AGDATCMCHECKTYPE", [ term; type_ ] when is_unknown r term ->
      Some (Reflection_checks.checked_hole r ctx type_)
  | "AGDATCMCHECKTYPE", [ term; type_ ] ->
      Some (Reflection_checks.check_type r ctx term type_)
  | "AGDATCMGETINSTANCES", [ meta ] ->
      Some (Goal_instances.instances r ctx meta)
  | "AGDATCMNORMALISE", [ term ] -> Some (evaluate_term Normalise r ctx term)
  | "AGDATCMREDUCE", [ term ] -> Some (evaluate_term Reduce r ctx term)
  | "AGDATCMQUOTEOMEGATERM", [ type_; value ]
  | "AGDATCMQUOTETERM", [ _; type_; value ] ->
      Some (quote_term r ctx ~computation type_ value)
  | "AGDATCMGETTYPE", [ name ] ->
      let id = Declarations.type_query_name r name in
      Some (Queries.get_type r ctx id)
  | "AGDATCMGETDEFINITION", [ name ] ->
      Some (Reflection_definitions.definition r ctx (Values.name r name))
  | "AGDATCMISMACRO", [ name ] ->
      let is_macro = Session.Ids.mem e.session.macros (Values.name r name) in
      Some (Queries.bool_value r is_macro)
  (* Options of the run *)
  | "AGDATCMASKREDUCEDEFS", [] -> Some (excluded_definitions r ctx)
  | "AGDATCMASKNORMALISATION", [] ->
      Some (Queries.bool_value r !(r.normalising))
  | "AGDATCMWITHRECONSTRUCTED", [ _; _; flag; computation ] ->
      Some (Reconstructed_constructors.reconstruct r ctx flag computation)
  (* Agda's NeedOptionAllowExec is recoverable through catchTC. *)
  | "AGDATCMEXEC", [ _; _; _ ] ->
      raise
        (Tc_run.Failed
           "Option --allow-exec needed to call external commands from macros")
  | "AGDATCMCOMMIT", [] ->
      commit r;
      unit ()
  (* Declarations *)
  | "AGDATCMFRESHNAME", [ text ] -> Some (fresh_name r text)
  | "AGDATCMDECLAREDEF", [ argument; type_ ] ->
      Declarations.declare_definition r ~postulate:false argument type_;
      unit ()
  | "AGDATCMDECLAREPOSTULATE", [ argument; type_ ] ->
      Declarations.declare_definition r ~postulate:true argument type_;
      unit ()
  | "AGDATCMDECLAREDATA", [ name; parameters; type_ ] ->
      ReflectedData.declare r name parameters type_;
      unit ()
  | "AGDATCMDEFINEDATA", [ name; constructors ] ->
      ReflectedData.define r name (Values.items r constructors);
      unit ()
  | _ -> None
