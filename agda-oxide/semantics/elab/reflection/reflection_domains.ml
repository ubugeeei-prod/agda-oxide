(* The types that [inferType] and [getContext] show as they were written.
   Each reading is checked by conversion against the inferred type, and is
   given up when its syntax is not known. *)

module Queries = Reflection_queries
module Checks = Reflection_checks

let is_datatype e id = id >= 0 && Option.is_some (Session.datatype_of e id)

(* Whether a type is built only from datatypes without arguments. *)
let rec plain e = function
  | Term.Pi (_, domain, body) ->
      Term.tick e.Session.core;
      let depth = Term.depth e.core in
      Term.enter e.core;
      let simple = plain e domain && plain e body in
      Term.restore_depth e.core depth;
      simple
  | Term.Def id -> is_datatype e id
  | _ -> false

(* The syntax of [source], if it still stands for [value]. *)
let reflect_written (r : Tc_run.t) (ctx : Session.ctx) source value sort =
  let e = r.e in
  if Unify.convertible e.core ctx.level (Session.eval e ctx source) value then
    Quotation.reflect_tc_term e ctx r.kit source sort
  else None

(* The type [value] of a closed term [checked]. *)
let closed (r : Tc_run.t) ctx checked value sort ~normalising =
  let e = r.e in
  let written =
    match checked with
    | _ when normalising || not (Tc_run.unrestricted r) -> None
    | Term.Pi _ when plain e checked -> (
        match Session.quote e ctx value with
        | Term.Sort (Term.Universe _) as universe ->
            Quotation.reflect_tc_term e ctx r.kit universe sort
        | _ -> None)
    | Term.Con id when id >= 0 -> (
        match (Term.global e.core id).type_ with
        | Term.Def _ as datatype when plain e datatype ->
            reflect_written r ctx datatype value sort
        | _ -> None)
    | _ -> None
  in
  match written with
  | Some term -> Session.eval e ctx term
  | None -> Queries.quote_value r ctx ~normalising value sort

(* Recover the checked domain before unfolding aliases. getContext
   sees only preceding binders, inferType sees all direct slots. *)
let direct (r : Tc_run.t) (ctx : Session.ctx) slot scope value sort =
  let e = r.e in
  let core = e.core in
  let starts_here (row : Session.row) =
    match row.rhs.node.body with
    | Some (body : Parse.expr) -> body.first = r.token
    | None -> false
  in
  match e.clause_source with
  | This ({ rows = row :: _; _ } as p)
    when Tc_run.unrestricted r && Tc_run.plain_numbering r
         && e.instance_obligations = []
         && p.owner >= 0 && p.flexible = 0 && p.boundaries = []
         && p.ctx.env == ctx.env && Tc_run.at_origin r ctx && slot >= 0
         && Checks.direct_goal r ctx p.target
         && slot < ctx.level && starts_here row
         && Reflected_clauses.direct_slots p
         && Quotation.variable_slot core ctx.level ctx.env (ctx.level - 1 - slot)
    -> (
      let signature = (Term.global core p.owner).type_ in
      match Quotation.signature_in_context core scope slot signature with
      | Some (Term.Pi (_, domain, _)) when plain e domain ->
          reflect_written r scope domain value sort
      | _ -> None)
  | _ -> None

(* A variable of the reflected context. *)
let rigid core (ctx : Session.ctx) = function
  | Term.Var index when index >= 0 && index < ctx.level ->
      Quotation.variable_slot core ctx.level ctx.env index
  | _ -> false

(* A variable, or a datatype applied to variables. *)
let rigid_argument e ctx argument =
  let core = e.Session.core in
  Term.tick core;
  match Term.spine_view [] argument with
  | Term.Def id, (_ :: _ as arguments) when is_datatype e id ->
      List.for_all (rigid core ctx) arguments
  | _ -> rigid core ctx argument

(* The type of a field applied to a receiver of a known record type, with the
   [parameters] last first. *)
let field_type (r : Tc_run.t) (ctx : Session.ctx) id ~receiver ~parameters
    result value sort =
  let e = r.e in
  let core = e.core in
  let same written actual =
    Unify.convertible core ctx.level
      (Session.eval e ctx written)
      (Session.eval e ctx actual)
  in
  let receiver_type =
    Reflection_holes.receiver_type core ~level:ctx.level ~rigid:(rigid core ctx)
      receiver
  in
  match (Session.Ids.find_opt e.session.fields id, receiver_type) with
  | Some (record, _), Some type_
    when List.length parameters = (Term.datatype_info core record).parameters
    -> (
      match Term.spine_view [] type_ with
      | Term.Def datatype, actual
        when record = datatype
             && List.compare_lengths actual parameters = 0
             && List.for_all2 same (List.rev parameters) actual ->
          let source =
            Quotation.substitute ~lambda_annotations:true core
              (receiver :: List.rev actual)
              result
          in
          reflect_written r ctx source value sort
      | _ -> None)
  | _ -> None

(* The type of [head] applied to [arguments], from its [signature]. Substitute
   only rigid variables and datatype applications to those variables. *)
let application_type (r : Tc_run.t) (ctx : Session.ctx) head arguments signature
    value sort =
  let e = r.e in
  let core = e.core in
  let unrestricted = Tc_run.unrestricted r in
  let reflect source = Quotation.reflect_tc_term e ctx r.kit source sort in
  let rec result supplied remaining signature =
    Term.tick core;
    match (remaining, signature) with
    | _ :: rest, Term.Pi (_, _, body) -> result (supplied + 1) rest body
    | _ :: _, _ -> None
    | [], Term.Def id when supplied > 0 && unrestricted && is_datatype e id ->
        reflect signature
    | [], Term.Pi _ when not (Term.free_in_prefix supplied signature) ->
        reflect signature
    | [], Term.Pi _
      when unrestricted && Tc_run.plain_numbering r && Tc_run.at_origin r ctx
           && List.for_all (rigid_argument e ctx) arguments ->
        let source =
          Quotation.substitute ~lambda_annotations:true core
            (List.rev arguments) signature
        in
        reflect_written r ctx source value sort
    | [], _ -> (
        match List.rev arguments with
        | receiver :: parameters
          when r.origin.level = 0 && unrestricted && r.kit.order = None
               && r.clause = None ->
            field_type r ctx head ~receiver ~parameters signature value sort
        | _ -> None)
  in
  result 0 arguments signature

(* For dependent products preserve the checked arguments before any
   reduction, then verify conversion against the inferred type. *)
let signature (r : Tc_run.t) (ctx : Session.ctx) checked value sort =
  let e = r.e in
  match Term.spine_view [] checked with
  | Term.Def id, arguments when id <> Term.erased -> (
      let signature = (Term.global e.core id).type_ in
      match (arguments, signature) with
      | [], Term.Sort (Term.Universe _)
        when Tc_run.unrestricted r && is_datatype e id ->
          Quotation.reflect_tc_term e ctx r.kit signature sort
      | [], Term.App _ -> Checks.global_equality r ctx id signature value sort
      | _ ->
          let signature = Unify.instantiate_solved e.core 0 signature in
          application_type r ctx id arguments signature value sort)
  | _ -> None

(* The carrier of two constructor endpoints can still contain a fresh
   parameter. Keep the checked fields available while withholding
   incomplete arguments. *)
let constructor_equality (r : Tc_run.t) (ctx : Session.ctx) source sort =
  let e = r.e in
  let constructor term =
    match Term.spine_view [] term with Term.Con _, _ -> true | _ -> false
  in
  match Term.spine_view [] source with
  | Term.Def id, [ _; _; left; right ]
    when Session.builtin e "EQUALITY" = Some id
         && Tc_run.at_origin r ctx && Tc_run.unrestricted r
         && (not (Eval.rewriting_active e.core))
         && constructor left && constructor right ->
      let withhold value type_ =
        Session.quote e ctx (Tc_run.withhold r ctx value (lazy type_))
      in
      Quotation.reflect_fields e ctx r.kit r.token ~withhold ~domain:true source
        (Lazy.force sort)
  | _ -> None

(* The type that a hole of the tactic was made with. *)
let hole_source (r : Tc_run.t) (ctx : Session.ctx) checked value =
  let e = r.e in
  match Term.spine_view [] checked with
  | Term.Meta id, _ when Tc_run.unrestricted r -> (
      match Session.Generated.find_opt id !(r.holes) with
      | Some (original, _, scope, Some source)
        when original == checked
             && (not (Term.meta_solved e.core id))
             && scope.level = ctx.level
             && Unify.convertible e.core ctx.level
                  (Session.eval e ctx source)
                  value ->
          Some source
      | _ -> None)
  | _ -> None

let hole (r : Tc_run.t) (ctx : Session.ctx) checked value sort =
  match hole_source r ctx checked value with
  | None -> Checks.clause_type r ctx checked value sort
  | Some source -> (
      match Quotation.reflect_tc_term r.e ctx r.kit source sort with
      | Some _ as term -> term
      | None -> constructor_equality r ctx source sort)

let inferred (r : Tc_run.t) (ctx : Session.ctx) checked value sort =
  let written =
    match checked with
    | Term.Var index -> direct r ctx (ctx.level - 1 - index) ctx value sort
    | _ -> None
  in
  match written with
  | Some _ -> written
  | None -> Checks.clause_type r ctx checked value sort
