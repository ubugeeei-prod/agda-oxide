module Values = Reflection_values
module Queries = Reflection_queries
module Declarations = Reflection_declarations

(* Recover a single direct field reference under a module's only
   parameter. No pattern compilation or reduction may change the
   original clause, telescope or binder names. *)
let definition (r : Values.run) (ctx : Session.ctx) id =
  let e = r.e in
  let core = e.core and kit = r.kit in
  let entry = Term.global core id in
  let fallback () = Queries.definition r ctx id in
  match (entry.definition, entry.type_) with
  | ( Term.Function
        {
          tree =
            Some
              (Term.Bind
                (Term.Body (Term.App (Term.Def projection, Term.Var 0) as body)));
          builtin = None;
          _;
        },
      Term.Pi (binder, (Term.Def record as domain), result) )
    when ctx.level = 0 && (not entry.sealed) && (not !(r.normalising))
         && r.excluded = Values.No_exclusions
         && record >= 0
         && (not (Session.Ids.mem e.session.fields id))
         && Session.Ids.find_opt e.session.module_parameters id = Some 1
         && Quotation.free_parameters e kit id = 0
         &&
         match Session.Ids.find_opt e.session.fields projection with
         | Some (owner, field) when owner = record ->
             let info = Term.datatype_info core record in
             info.parameters = 0 && not (Term.irrelevant_field info field)
         | _ -> false -> (
      let inner =
        Session.bind e ctx binder.name binder (Session.eval e ctx domain)
      in
      match
        ( Quotation.reflect_tc_term e ctx kit domain
            (lazy (Term.global core record).type_value),
          Quotation.reflect_tc_term e inner kit body
            (lazy (Session.eval e inner result)) )
      with
      | Some ty, Some term ->
          let build name = Quotation.construct (Values.need e r.token name) in
          let telescope =
            Quotation.construct
              (Declarations.sigma_pair r)
              [ Term.Lit (Term.text binder.name); Quotation.arg kit binder ty ]
          in
          let pattern =
            Quotation.arg kit binder
              (build "AGDAPATVAR" [ Term.Lit (Term.Nat 0) ])
          in
          let clause =
            build "AGDACLAUSECLAUSE"
              [
                Quotation.list kit [ telescope ];
                Quotation.list kit [ pattern ];
                term;
              ]
          in
          Session.eval e ctx
            (build "AGDADEFINITIONFUNDEF" [ Quotation.list kit [ clause ] ])
      | _ -> fallback ())
  | _ -> fallback ()

let rec plain e = function
  | Term.Pi (_, domain, body) ->
      Term.tick e.Session.core;
      let depth = Term.depth e.core in
      Term.enter e.core;
      let simple = plain e domain && plain e body in
      Term.restore_depth e.core depth;
      simple
  | Term.Def head when head >= 0 -> Option.is_some (Session.datatype_of e head)
  | _ -> false

let closed (r : Values.run) ctx checked value sort ~normalising =
  let e = r.e in
  let written =
    if normalising || r.excluded <> Values.No_exclusions then None
    else
      match checked with
      | Term.Pi _ when plain e checked -> (
          match Session.quote e ctx value with
          | Term.Sort (Term.Universe _) as ty ->
              Quotation.reflect_tc_term e ctx r.kit ty sort
          | _ -> None)
      | Term.Con id when id >= 0 -> (
          match (Term.global e.core id).type_ with
          | Term.Def _ as ty
            when plain e ty
                 && Unify.convertible e.core ctx.level (Session.eval e ctx ty)
                      value ->
              Quotation.reflect_tc_term e ctx r.kit ty sort
          | _ -> None)
      | _ -> None
  in
  match written with
  | Some term -> Session.eval e ctx term
  | None -> Queries.quote_value r ctx ~normalising value sort

(* For an unsplit clause with direct variable patterns, recover the
   original checked domain before any aliases could have unfolded.
   getContext sees only the preceding binders, inferType sees all. *)
let direct (r : Values.run) (ctx : Session.ctx) slot scope value sort =
  let e = r.e in
  let core = e.core in
  match e.clause_source with
  | This ({ rows = row :: _; _ } as p)
    when r.excluded = Values.No_exclusions
         && r.kit.order = None && r.clause = None && r.inserted = []
         && e.instance_obligations = []
         && p.owner >= 0 && p.flexible = 0 && p.boundaries = []
         && p.ctx.env == ctx.env && r.origin.env == ctx.env && slot >= 0
         && (match Session.Generated.min_binding_opt !(r.holes) with
            | Some (_, (_, goal, scope, _)) ->
                scope.env == ctx.env && goal == p.target
            | None -> false)
         && slot < ctx.level
         && Option.fold ~none:false
              ~some:(fun (expr : Parse.expr) -> expr.first = r.token)
              row.rhs.node.body
         && Reflected_clauses.direct_slots p
         && Quotation.variable_slot core ctx.level ctx.env (ctx.level - 1 - slot)
    -> (
      let signature = (Term.global core p.owner).type_ in
      match Quotation.signature_in_context core scope slot signature with
      | Some (Term.Pi (_, domain, _))
        when plain e domain
             && Unify.convertible core scope.level
                  (Session.eval e scope domain)
                  value ->
          Quotation.reflect_tc_term e scope r.kit domain sort
      | _ -> None)
  | _ -> None

(* For dependent products preserve the checked arguments before any
   reduction. Substitute only rigid variables and datatype applications
   to those variables, then verify conversion against the inferred type. *)
let signature (r : Values.run) (ctx : Session.ctx) checked value sort =
  let core = r.e.core in
  let head, inputs = Term.spine_view [] checked in
  let rigid = function
    | Term.Var i when i < ctx.level && i >= 0 ->
        Quotation.variable_slot core ctx.level ctx.env i
    | _ -> false
  in
  let written arg =
    Term.tick core;
    match Term.spine_view [] arg with
    | Term.Def id, (_ :: _ as args)
      when id >= 0 && Option.is_some (Session.datatype_of r.e id) ->
        List.for_all rigid args
    | _ -> rigid arg
  in
  let rec apply supplied arguments signature =
    Term.tick core;
    match (arguments, signature) with
    | [], Term.Def id
      when supplied > 0 && id >= 0
           && r.excluded = Values.No_exclusions
           && Option.is_some (Session.datatype_of r.e id) ->
        Quotation.reflect_tc_term r.e ctx r.kit signature sort
    | [], Term.Pi _ when not (Term.free_in_prefix supplied signature) ->
        Quotation.reflect_tc_term r.e ctx r.kit signature sort
    | [], Term.Pi _
      when r.excluded = Values.No_exclusions
           && r.kit.order = None && r.inserted = [] && r.clause = None
           && r.origin.env == ctx.env
           && List.for_all written inputs ->
        let result =
          Quotation.substitute ~lambda_annotations:true core (List.rev inputs)
            signature
        in
        if Unify.convertible core ctx.level (Session.eval r.e ctx result) value
        then Quotation.reflect_tc_term r.e ctx r.kit result sort
        else None
    | _ :: rest, Term.Pi (_, _, body) -> apply (supplied + 1) rest body
    | _ -> None
  in
  match (head, inputs) with
  | Term.Def id, arguments when id <> Term.erased -> (
      let signature = (Term.global core id).Term.type_ in
      match (arguments, signature) with
      | [], Term.Sort (Term.Universe _)
        when id >= 0
             && r.excluded = Values.No_exclusions
             && Option.is_some (Session.datatype_of r.e id) ->
          Quotation.reflect_tc_term r.e ctx r.kit signature sort
      | _ -> apply 0 arguments (Unify.instantiate_solved core 0 signature))
  | _ -> None

let hole (r : Values.run) (ctx : Session.ctx) checked value sort =
  let fallback () = Queries.clause_type r ctx checked value sort in
  match Term.spine_view [] checked with
  | Term.Meta id, _ when r.excluded = Values.No_exclusions -> (
      match Session.Generated.find_opt id !(r.holes) with
      | Some (original, _, scope, Some source)
        when original == checked
             && (not (Term.meta_solved r.e.core id))
             && scope.level = ctx.level
             && Unify.convertible r.e.core ctx.level
                  (Session.eval r.e ctx source)
                  value ->
          Quotation.reflect_tc_term r.e ctx r.kit source sort
      | _ -> fallback ())
  | _ -> fallback ()

let inferred (r : Values.run) (ctx : Session.ctx) checked value sort =
  let written =
    match checked with
    | Term.Var index -> direct r ctx (ctx.level - 1 - index) ctx value sort
    | _ -> None
  in
  match written with
  | Some _ -> written
  | None -> Queries.clause_type r ctx checked value sort

(* Reordered entries need the full environment but only their own
   prefix of the reflected telescope. Withhold escaping domains when
   that order is unavailable. *)
let context (r : Values.run) (ctx : Session.ctx) =
  let e = r.e in
  let pair = Declarations.sigma_pair r in
  let entry slot (binder : Term.binder) type_ =
    Term.tick e.core;
    let name = if binder.name = "" then "_" else binder.name in
    let type_ = Lazy.force type_ in
    let inner = Context.truncate ctx slot in
    let value = Session.eval e inner type_ in
    let normalising =
      r.excluded = Values.No_exclusions
      && !(r.normalising)
      && Queries.can_reflect r value
    in
    let domain =
      match r.kit.order with
      | Some order -> (
          let kit =
            {
              r.kit with
              order = Some { order with prefix = order.ranks.(slot) };
            }
          in
          match
            if normalising then
              Quotation.reflect_normal_form e ctx kit value
                (lazy (Queries.sort_of r ctx value))
            else None
          with
          | Some term -> term
          | None -> Eval.quote e.core ctx.level (Values.withheld_value r))
      | None -> (
          let escapes = ref false in
          Context.iter_free_levels ctx.level
            (fun i -> if i >= slot then escapes := true)
            (Eval.quote e.core ctx.level value);
          if !escapes then Eval.quote e.core ctx.level (Values.withheld_value r)
          else
            let sort = lazy (Queries.reflected_sort r inner type_) in
            let written =
              if !(r.normalising) then None
              else direct r ctx slot inner value sort
            in
            match written with
            | Some term -> term
            | None ->
                Eval.quote e.core ctx.level
                  (Queries.quote_value r inner ~normalising value sort))
    in
    Quotation.construct pair
      [ Term.Lit (Term.text name); Quotation.arg r.kit binder domain ]
  in
  Quotation.list r.kit (Values.context_entries r ctx entry)
