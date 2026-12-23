(* Recover a field domain or the result of the clause telescope using
   the original checked syntax and the clause's rigid substitution. *)

module Values = Reflection_values
module Results = Generated_results
module Terms = Reflected_terms

(* A request for the syntax of [type_], the type of [checked]. *)
type query = {
  r : Tc_run.t;
  ctx : Session.ctx;
  checked : Term.term;
  type_ : Term.value;
  sort : Term.value Lazy.t;
}

(* The signature does not determine the written syntax. *)
exception Unavailable

let require = function Some value -> value | None -> raise Unavailable

let owner_signature { r; ctx; _ } owner =
  let core = r.e.core in
  Quotation.signature_in_context core ctx ctx.level
    (Term.global core owner).type_

let constructor_signature (e : Session.state) id =
  require (Session.Ids.find_opt e.session.constructor_signatures id)

let variable { r; ctx; _ } = function
  | Term.VRigid (slot, [])
    when slot >= 0 && slot < ctx.level
         && Quotation.variable_slot r.e.core ctx.level ctx.env
              (ctx.level - 1 - slot) ->
      Term.var (ctx.level - 1 - slot)
  | _ -> raise Unavailable

(* The term in a slot: a variable or a constructor of variables. *)
let argument ({ r; ctx; _ } as query) slot =
  let core = r.e.core in
  if slot < 0 || slot >= ctx.level then raise Unavailable;
  match Context.slot_value core ctx slot with
  | Term.VLit (Term.Nat 0) when core.nat_zero >= 0 -> Term.Con core.nat_zero
  | Term.VCon (id, fields) ->
      List.fold_left
        (fun term field ->
          Term.tick core;
          Term.App (term, variable query (Eval.force_operand core field)))
        (Term.Con id) (List.rev fields)
  | value -> variable query value

(* What a signature leaves after the exposed arguments. *)
let rec result_after query arguments signature = function
  | [] -> Quotation.substitute query.r.e.core arguments signature
  | (slot : Session.exposed) :: rest -> (
      Term.tick query.r.e.core;
      match signature with
      | Term.Pi (binder, _, body)
        when binder.visibility = slot.exposed_visibility ->
          let argument = argument query slot.exposed_slot in
          result_after query (argument :: arguments) body rest
      | _ -> raise Unavailable)

(* The domain of the last exposed argument. *)
let rec last_domain query arguments signature = function
  | [] -> raise Unavailable
  | (slot : Session.exposed) :: rest -> (
      let core = query.r.e.core in
      Term.tick core;
      match signature with
      | Term.Pi (binder, domain, body)
        when binder.visibility = slot.exposed_visibility ->
          if rest = [] then Quotation.substitute core arguments domain
          else
            let argument = argument query slot.exposed_slot in
            last_domain query (argument :: arguments) body rest
      | _ -> raise Unavailable)

(* Take the last [count] arguments off an application. *)
let rec parameter_prefix core count arguments term =
  if count = 0 then (term, arguments)
  else
    match term with
    | Term.App (fn, argument) ->
        Term.tick core;
        parameter_prefix core (count - 1) (argument :: arguments) fn
    | _ -> raise Unavailable

(* In [… {y z} → y ≡ z → x ≡ y → …], the continuation can supply
   the syntax of y. Its index moves from 1 to 2 under the proof binder.
   A written y retains precedence over the continuation. *)
let shared_endpoint { r; ctx; _ } consumed previous expected domain =
  let e = r.e in
  let core = e.core in
  let equality term =
    match Term.spine_view [] term with
    | Term.Def id, [ _; _; left; right ]
      when Session.builtin e "EQUALITY" = Some id ->
        (left, right)
    | _ -> raise Unavailable
  in
  let rec result signature given = function
    | [] -> Quotation.substitute core given signature
    | argument :: rest -> (
        Term.tick core;
        match signature with
        | Term.Pi (_, _, body) -> result body (argument :: given) rest
        | _ -> raise Unavailable)
  in
  match (consumed, Term.spine_view [] previous) with
  | last :: endpoint :: rest, (Term.Def id, (_ :: _ as arguments))
    when id <> Term.erased -> (
      try
        match
          (equality expected, snd (equality domain), Term.spine_view [] endpoint)
        with
        | (Term.Var 1, Term.Var 0), Term.Var 2, (Term.Meta meta, _)
          when Term.meta_solved core meta ->
            let written, _ =
              equality (result (Term.global core id).type_ [] arguments)
            in
            if
              Unify.convertible core ctx.level
                (Session.eval e ctx endpoint)
                (Session.eval e ctx written)
            then last :: written :: rest
            else consumed
        | _ -> consumed
      with Unavailable -> consumed)
  | _ -> consumed

(* The domain that follows [arguments] in a signature. *)
let rec next_domain query arguments consumed signature =
  let core = query.r.e.core in
  Term.tick core;
  match (arguments, signature) with
  | [], Term.Pi (_, domain, _) -> Quotation.substitute core consumed domain
  | [ previous ], Term.Pi (_, expected, Term.Pi (_, domain, _)) ->
      let consumed = shared_endpoint query consumed previous expected domain in
      Quotation.substitute core (previous :: consumed) domain
  | argument :: rest, Term.Pi (_, _, body) ->
      next_domain query rest (argument :: consumed) body
  | _ -> raise Unavailable

(* Keep the literal instance name before unfolding its record value. *)
let expand (r : Tc_run.t) head arguments =
  let e = r.e in
  match head with
  | Term.Def id when not (Tc_run.unrestricted r) -> (
      match Session.Ids.find_opt e.session.bound_copies id with
      | Some count when List.compare_length_with arguments count >= 0 ->
          Some (Quotation.let_body e r.token id arguments)
      | _ -> None)
  | Term.Meta meta -> (
      match Session.Ids.find_opt e.session.instance_terms meta with
      | Some (count, (Term.Def _ as found)) when List.length arguments = count
        ->
          Some found
      | _ -> None)
  | _ -> None

(* Reflect recovered syntax, if it still denotes the requested type. *)
let reflect { r; ctx; type_; sort; _ } written =
  let e = r.e in
  let core = e.core in
  let written =
    Quotation.map_variables ~expand:(expand r) core
      (fun bound index -> Term.var (bound + index))
      written
  in
  let written = Unify.instantiate_solved core ctx.level written in
  if Unify.convertible core ctx.level (Session.eval e ctx written) type_ then
    match Quotation.reflect_tc_term e ctx r.kit written sort with
    | Some _ as result -> result
    | None -> Terms.partial_type r ctx written type_ sort
  else None

(* A definition applied to withheld arguments. *)
let fixed_name { r; ctx; _ } id =
  let name = Term.Lit (Term.Name (Term.Defined_name id)) in
  let arguments = Session.quote r.e ctx (Tc_run.withheld_value r) in
  Some (Term.App (Term.App (Term.Con r.kit.def, name), arguments))

(* The head that a type keeps under every instance of its variables. *)
let fixed_head ?(projection = false) ({ r; type_; _ } as query) term =
  let e = r.e in
  let core = e.core in
  match (Term.spine_view [] term, Eval.force core type_) with
  | (Term.Def id, _ :: _ | Term.Proj (_, _, id), _), _
    when projection && Session.Ids.mem e.session.field_names id ->
      Option.bind (Session.projection_origin e id) (fixed_name query)
  | (Term.Def id, (_ :: _ as arguments)), _
    when projection && id >= 0 && Option.is_none (Session.datatype_of e id) ->
      Option.bind
        (Forwarded_projections.forwarded_projection e id arguments)
        (fixed_name query)
  | (Term.Def id, _ :: _), Term.VDef (actual, _)
    when id = actual && id <> Term.erased -> (
      match (Term.global core id).definition with
      | Term.Datatype _ -> fixed_name query id
      | _ -> None)
  | _ -> None

(* The fixed head of the result after the exposed arguments. *)
let rec fixed_result ?projection query signature slots =
  Term.tick query.r.e.core;
  match (signature, slots) with
  | Term.Pi (binder, _, body), (slot : Session.exposed) :: rest
    when binder.visibility = slot.exposed_visibility ->
      fixed_result ?projection query body rest
  | _, [] -> fixed_head ?projection query signature
  | _ -> None

let fixed_type ?projection query type_ = fixed_result ?projection query type_ []

(* Fields come last first. Only fresh, distinct variables in telescope
   order identify a field unambiguously. *)
let earlier_fields core ~last ~upper slot fields =
  let rec earlier upper found = function
    | [] -> require found
    | field :: rest -> (
        Term.tick core;
        match Eval.force_operand core field with
        | Term.VRigid (variable, []) when variable > last && variable < upper ->
            earlier variable (if variable = slot then Some rest else found) rest
        | _ -> raise Unavailable)
  in
  earlier upper None fields

let wrapped_domain core term = require (Quotation.wrapped_domain core term)

(* A pattern can alias a function stored in a constructor. Use the
   predicate from the generated telescope before any later split. *)
let pattern_domain ({ r; ctx; _ } as query) (p : Session.problem) index =
  let e = r.e in
  let core = e.core in
  let rec binder count term =
    Term.tick core;
    match term with
    | Term.Pi (_, domain, _) when count = 0 -> domain
    | Term.Pi (_, _, body) when count > 0 -> binder (count - 1) body
    | _ -> raise Unavailable
  in
  if p.ctx.level > ctx.level then raise Unavailable;
  let last =
    match p.exposed with
    | { exposed_slot = slot; _ } :: _ when slot >= 0 && slot < p.ctx.level ->
        slot
    | _ -> raise Unavailable
  in
  let slot =
    match Context.slot_value core ctx (ctx.level - 1 - index) with
    | Term.VRigid (slot, []) when slot > last && slot < p.ctx.level -> slot
    | _ -> raise Unavailable
  in
  let id, fields =
    match Context.slot_value core ctx last with
    | Term.VCon (id, fields) -> (id, fields)
    | _ -> raise Unavailable
  in
  let previous = earlier_fields core ~last ~upper:p.ctx.level slot fields in
  let info = Term.constructor_info core id in
  let position = info.parameters + List.length previous in
  let domain =
    match binder position (constructor_signature e id) with
    | Term.Pi (b, domain, _) when b.visibility = Term.Explicit -> domain
    | term -> wrapped_domain core term
  in
  match
    ( Term.spine_view [] domain,
      Term.spine_view [] (binder last (Term.global core p.owner).type_) )
  with
  | (Term.Var i, [ _ ]), (Term.Def data, parameters)
    when data = info.datatype && i >= position - info.parameters && i < position
    -> (
      match List.nth_opt parameters (position - 1 - i) with
      | Some (Term.Lam (_, body)) -> fixed_type query body
      | _ -> None)
  | _ -> None

(* Whether [checked] is the hole whose type is [target]. With [initial],
   the first hole of the run may have a convertible type. *)
let is_hole_of { r; ctx; checked; _ } ~initial target =
  match Term.spine_view [] checked with
  | Term.Meta meta, _ -> (
      match Session.Generated.find_opt meta !(r.holes) with
      | Some (_, type_, scope, _) ->
          scope.env == ctx.env
          && (type_ == target
             || initial && Tc_run.at_origin r scope
                && meta = fst (Session.Generated.min_binding !(r.holes))
                && Unify.convertible r.e.core ctx.level type_ target)
      | _ -> false)
  | _ -> false

(* Whether the run computes the body of the clause [row]. *)
let is_clause_body { r; ctx; _ } (p : Session.problem) (row : Session.row) =
  p.owner >= 0 && p.boundaries = [] && p.ctx.level = ctx.level
  && Tc_run.at_origin r ctx
  &&
  match row.rhs.node.body with
  | Some body -> body.first = r.token
  | None -> false

let is_with_function (e : Session.state) (p : Session.problem) =
  p.owner >= 0 && Session.Ids.mem e.with_parents p.owner

(* The goal of a clause while some definitions are excluded. *)
let restricted_goal query (p : Session.problem) =
  let e = query.r.e in
  let field = Copattern_goals.goal e p ~argument:(argument query) in
  match Option.bind field (reflect query) with
  | Some _ as goal -> goal
  | None when not (Argument_goals.direct_slots p) -> None
  | None -> (
      match owner_signature query p.owner with
      | Some term -> reflect query term
      | None when p.flexible = 0 ->
          let signature = (Term.global e.core p.owner).type_ in
          reflect query (result_after query [] signature (List.rev p.exposed))
      | None -> None)

(* The fixed head of the explicit domain that follows [count] binders. *)
let rec domain_at query count signature =
  Term.tick query.r.e.core;
  match signature with
  | Term.Pi (_, domain, _) when count = 0 ->
      fixed_type ~projection:true query domain
  | Term.Pi (_, _, body) -> domain_at query (count - 1) body
  | _ -> None

(* A function field in a generated with clause can already have
   a specialized domain in its checked closure. *)
let applied_variable_goal ({ r; ctx; _ } as query) index =
  let e = r.e in
  match e.clause_source with
  | This p when is_with_function e p && index >= 0 && index < ctx.level -> (
      let slot = ctx.level - 1 - index in
      match Eval.force e.core (Context.slot_type ctx slot) with
      | Term.VPi (_, _, { body = Term.Pi (binder, domain, _); _ })
        when binder.visibility = Term.Explicit ->
          fixed_type query domain
      | _ -> None)
  | _ -> None

(* The generated telescope is in slot order, unlike the source
   patterns after moving the with argument before a parameter. *)
let variable_goal ({ r; ctx; _ } as query) index =
  let e = r.e in
  let core = e.core in
  let rec parameter_domain slot signature =
    Term.tick core;
    match signature with
    | Term.Pi (_, Term.Pi (binder, domain, _), _)
      when slot = 0 && binder.visibility = Term.Explicit ->
        fixed_type query domain
    | Term.Pi (_, _, body) when slot > 0 -> parameter_domain (slot - 1) body
    | _ -> None
  in
  match e.clause_source with
  | This p
    when p.flexible = 0 && is_with_function e p
         && Quotation.variable_slot core ctx.level ctx.env index ->
      parameter_domain (ctx.level - 1 - index) (Term.global core p.owner).type_
  | This p
    when p.flexible = 0 && is_with_function e p && p.boundaries = []
         && index >= 0 && index < ctx.level ->
      pattern_domain query p index
  | _ -> None

let definition_goal ({ r; ctx; _ } as query) fn id arguments target =
  let e = r.e in
  let core = e.core in
  let signature = (Term.global core id).type_ in
  let reversed =
    match e.clause_source with
    | This p
      when Argument_goals.direct_slots p
           && Tc_run.at_origin r ctx
           && Option.is_some (Session.path_type e target) ->
        Option.bind (Quotation.reversed_path e ctx p fn) (reflect query)
    | _ -> None
  in
  let rec wrapped arguments type_ =
    Term.tick core;
    match (arguments, type_) with
    | [], _ -> fixed_type ~projection:true query (wrapped_domain core type_)
    | _ :: rest, Term.Pi (_, _, body) -> wrapped rest body
    | _ -> None
  in
  (* A with pattern can give an earlier variable
     another slot in the generated telescope. *)
  let rename bound index =
    let slot = ctx.level - 1 - index in
    match variable query (Context.slot_value core ctx slot) with
    | Term.Var actual -> Term.var (bound + actual)
    | _ -> raise Unavailable
  in
  match reversed with
  | Some _ -> reversed
  | None -> (
      match next_domain query arguments [] signature with
      | exception Unavailable -> wrapped arguments signature
      | domain -> (
          let depth = Term.depth core in
          match
            Quotation.map_variables ~module_prefix:(e, r.kit, ctx.level) core
              rename domain
          with
          | renamed -> reflect query (Quotation.path_domain e ctx renamed)
          | exception Unavailable ->
              Term.restore_depth core depth;
              domain_at query (List.length arguments) signature))

let constructor_goal ({ r; ctx; _ } as query) id arguments target signature =
  let e = r.e in
  let info = Term.constructor_info e.core id in
  let restricted = Tc_run.restricts_functions r in
  let position = info.parameters + List.length arguments in
  match (domain_at query position signature, arguments, e.clause_source) with
  | None, [ first ], This p when p.ctx.env == ctx.env && restricted ->
      Option.bind (Argument_goals.pair_goal r p info first) (reflect query)
  | None, [], This p
    when p.ctx.level = ctx.level && restricted && p.owner >= 0
         && p.flexible = ctx.level && p.exposed = [] && p.boundaries = [] ->
      Option.bind
        (Argument_goals.first_goal e ctx p info target signature)
        (reflect query)
  | None, [], This p when p.ctx.level = ctx.level ->
      Option.bind
        (Results.generated_parameter e p info target signature)
        (fixed_type query)
  | result, _, _ -> result

(* The goal of an operand comes from the function [fn] that takes it. *)
let operand_goal query fn target =
  let e = query.r.e in
  match Term.spine_view [] fn with
  | Term.Var index, [ _ ] -> applied_variable_goal query index
  | Term.Var index, [] -> variable_goal query index
  | Term.Def id, arguments when id <> Term.erased ->
      definition_goal query fn id arguments target
  | Term.Con id, arguments ->
      Option.bind
        (Session.Ids.find_opt e.session.constructor_signatures id)
        (constructor_goal query id arguments target)
  | _ -> None

(* Whether a clause under construction can use its owner's whole signature. *)
let keeps_signature { r; ctx; type_; _ } (p : Session.problem) =
  let e = r.e in
  let core = e.core in
  Option.is_some (Session.path_type e type_)
  || Tc_run.unrestricted r && p.ctx.env == ctx.env
     &&
     match Eval.force core type_ with
     | Term.VPi _ -> p.exposed <> []
     | Term.VDef (id, _) when not e.shadowing ->
         Session.builtin e "EQUALITY" = Some id
         && Quotation.variable_slot core ctx.level ctx.env 0
     | _ -> false

(* The result type of the clause's function. *)
let result_goal ({ r; ctx; _ } as query) (p : Session.problem) =
  let e = r.e in
  let core = e.core in
  let signature = (Term.global core p.owner).type_ in
  let rec lifted count signature =
    Term.tick core;
    match signature with
    | Term.Pi (_, _, body) when count > 0 -> lifted (count - 1) body
    | _ when count = 0 ->
        let projection = p.flexible > 0 && p.exposed = [] in
        fixed_type ~projection query signature
    | _ -> None
  in
  let generated () =
    if not (Session.Ids.mem e.with_parents p.owner) then None
    else
      match lifted ctx.level signature with
      | Some _ as result -> result
      | None -> Option.bind (Results.generated_result e p) (fixed_type query)
  in
  if p.flexible > 0 then lifted ctx.level signature
  else
    let exposed = List.rev p.exposed in
    match result_after query [] signature exposed with
    | written -> (
        match Term.spine_view [] written with
        | Term.Def _, _ -> reflect query written
        | Term.Pi _, _ -> (
            match generated () with
            | Some _ as result -> result
            | None -> reflect query written)
        | _ -> None)
    | exception Unavailable -> (
        match fixed_result ~projection:true query signature exposed with
        | Some _ as result -> result
        | None -> generated ())

(* The type of a variable that the last constructor pattern binds. *)
let pattern_field_goal ({ r; ctx; _ } as query) (p : Session.problem) ~last
    index =
  let e = r.e in
  let core = e.core in
  match Context.slot_value core ctx last with
  | Term.VCon (id, fields) ->
      let previous =
        earlier_fields core ~last ~upper:p.ctx.level
          (ctx.level - 1 - index)
          fields
        |> List.rev_map (fun field ->
               variable query (Eval.force_operand core field))
      in
      let info = Term.constructor_info core id in
      let source =
        last_domain query [] (Term.global core p.owner).type_
          (List.rev p.exposed)
      in
      let datatype, parameters =
        parameter_prefix core info.parameters [] source
      in
      (match Eval.force core (Session.eval e ctx datatype) with
      | Term.VDef (actual, []) when actual = info.datatype -> ()
      | _ -> raise Unavailable);
      reflect query
        (next_domain query (parameters @ previous) []
           (constructor_signature e id))
  | _ -> None

let recover (r : Tc_run.t) (ctx : Session.ctx) checked type_ sort =
  let query = { r; ctx; checked; type_; sort } in
  let e = r.e in
  try
    match (e.operand_goal, e.clause_source, checked) with
    | _, This ({ rows = row :: _; _ } as p), _
      when (not (Tc_run.unrestricted r))
           && is_clause_body query p row
           && (Argument_goals.direct_slots p || e.active_copatterns <> [])
           && is_hole_of query ~initial:true p.target ->
        restricted_goal query p
    | Some (token, fn, target), _, _
      when token = r.token && is_hole_of query ~initial:true target ->
        operand_goal query fn target
    | _, This ({ rows = row :: _; _ } as p), _
      when p.flexible > 0
           && Argument_goals.direct_slots p
           && is_clause_body query p row
           && is_hole_of query ~initial:true p.target
           && keeps_signature query p ->
        Option.bind (owner_signature query p.owner) (reflect query)
    | _, This ({ rows = row :: _; _ } as p), _
      when is_clause_body query p row
           && (p.flexible = 0 || Results.single_pattern p
              || (e.shadowing && p.flexible = ctx.level && p.exposed = []))
           && is_hole_of query
                ~initial:
                  (p.flexible > 0
                  || Session.Ids.mem e.with_parents p.owner
                  || Reflection_holes.closed_alias r ctx checked p)
                p.target ->
        result_goal query p
    | ( _,
        This ({ exposed = { exposed_slot = last; _ } :: _; _ } as p),
        Term.Var index )
      when p.owner >= 0 && p.flexible = 0 && p.boundaries = []
           && p.ctx.level <= ctx.level && last >= 0 && last < p.ctx.level ->
        pattern_field_goal query p ~last index
    | _ -> None
  with Unavailable -> None
