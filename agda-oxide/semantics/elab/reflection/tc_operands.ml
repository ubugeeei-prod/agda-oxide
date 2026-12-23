(* The arguments that a metaprogram passes on, and the fields of otherwise
   opaque constructors, whose checked syntax survives evaluation. *)

module Kit = Quotation_kit
module Terms = Written_terms
module Solved = Solved_terms

let construct, arg = Kit.(construct, arg)
let eta_contract = Eta_contraction.eta_contract
let variable_slot = Quotation_variables.variable_slot

(* Some part has no syntax to show, so the caller keeps the whole opaque. *)
exception Unavailable

type reading = {
  e : Session.state;
  ctx : Context.t;
  kit : Kit.kit;
  token : int;
  (* The stand-in for a field whose syntax is gone, by its value and type. *)
  withhold : Term.value -> Term.value -> Term.term;
}

let recorded r source =
  let { e; ctx; token; _ } = r in
  Solved.instantiate ~read_back:false e token ctx.Context.level ctx.env source

let reflect_recorded r term type_ =
  Tc_quotation.reflect_tc_term ~operand:true r.e r.ctx r.kit
    (eta_contract r.e term) type_

let name id = Term.Lit (Term.Name (Term.Defined_name id))

(* A later field can depend on an earlier one, so the constructor's
   telescope is instantiated with the actual parameters and field values.
   The reflected parameters themselves remain [unknown]. *)
let rec field r source expected =
  let core = r.e.Session.core in
  Term.tick core;
  let depth = Term.depth core in
  Term.enter core;
  let result =
    match Term.spine_view [] source with
    | Term.Con id, fields -> constructor r id fields expected
    | _ -> (
        let shown =
          Kit.when_supported (fun () ->
              reflect_recorded r (recorded r source) (lazy expected))
        in
        match shown with
        | Some term -> term
        | None -> r.withhold (Eval.eval core r.ctx.Context.env source) expected)
  in
  Term.restore_depth core depth;
  result

and constructor r id fields expected =
  let { e; kit; _ } = r in
  let core = e.Session.core in
  let info = Term.constructor_info core id in
  let applied = function Term.EApp _ -> true | Term.EProj _ -> false in
  match Eval.force core expected with
  | Term.VDef (datatype, spine)
    when datatype = info.Term.datatype
         && List.compare_length_with fields info.fields = 0
         && List.for_all applied spine ->
      let free = Kit.free_parameters e kit datatype in
      let rec parameters index type_ values shown =
        if index = info.parameters then arguments r type_ fields shown
        else
          match (Eval.force core type_, values) with
          | Term.VPi (binder, _, next), value :: values ->
              Term.tick core;
              let shown =
                if index < free then shown
                else arg kit binder (Term.Con kit.unknown) :: shown
              in
              parameters (index + 1)
                (Eval.instantiate core next value)
                values shown
          | _ -> raise Unavailable
      in
      let signature = (Term.global core id).Term.type_value in
      let arguments =
        parameters 0 signature (Session.arguments_of_spine e spine) []
      in
      construct kit.con [ name id; Kit.list kit arguments ]
  | _ -> raise Unavailable

(* The reflected arguments of a head of type [type_], after the ones in
   [shown], which is in reverse. *)
and arguments r type_ terms shown =
  let core = r.e.Session.core in
  match terms with
  | [] -> List.rev shown
  | term :: rest -> (
      match Eval.force core type_ with
      | Term.VPi (binder, domain, next) when not binder.Term.irrelevant ->
          let body = field r term domain in
          let value = Eval.eval core r.ctx.Context.env term in
          arguments r
            (Eval.instantiate core next value)
            rest
            (arg r.kit binder body :: shown)
      | _ -> raise Unavailable)

(* The term that unquote gave the hole [source], when it is still that. *)
let unquoted_source r source =
  let { e; ctx; _ } = r in
  let core = e.Session.core in
  match Term.spine_view [] source with
  | Term.Meta meta, _ -> (
      match List.assoc_opt meta e.unquoted with
      | Some (hole, solution, level)
        when level = ctx.Context.level
             && Term.equal_terms hole source
             && Unify.convertible core level
                  (Eval.eval core ctx.env source)
                  (Eval.eval core ctx.env solution) ->
          solution
      | _ -> source)
  | _ -> source

(* Whether [id] is a definition that Agda would show by its own name.
   Outside a domain it has to be one that can reduce. *)
let shows_name ~domain e id =
  let core = e.Session.core in
  let reduces () =
    match (Term.global core id).definition with
    | Term.Function _ | Term.Primitive _ -> true
    | _ -> false
  in
  id <> Term.erased
  && (domain || reduces ())
  && (not (Session.Ids.mem e.session.let_values id))
  && (not (Session.Ids.mem e.session.fields id))
  && (not (Tc_quotation.lifted_lambda core id))
  && Some id <> Session.builtin e "PATHAPPLY"

(* The arguments of [id] after the parameters of its enclosing module, which
   have to be written as the variables of the context. *)
let definition ~domain r id terms =
  let { e; ctx; kit; _ } = r in
  let core = e.Session.core in
  let free = Kit.free_parameters e kit id in
  let rec supply index type_ terms =
    if index = free then arguments r type_ terms []
    else
      match (Eval.force core type_, terms) with
      | Term.VPi (_, _, body), (Term.Var v as argument) :: rest
        when (not domain) && v >= 0
             && v = ctx.Context.level - 1 - index
             && variable_slot core ctx.level ctx.env v ->
          Term.tick core;
          supply (index + 1)
            (Eval.instantiate core body (Eval.eval core ctx.env argument))
            rest
      | _ -> raise Unavailable
  in
  let arguments = supply 0 (Term.global core id).Term.type_value terms in
  construct kit.def [ name id; Kit.list kit arguments ]

(* In an otherwise opaque constructor, expose the fields whose checked syntax
   survives. Implicit arguments solved without syntax remain opaque, while
   the checked domain still records an unreduced head and its spine. *)
let reflect_fields e ctx kit token ~withhold ~domain source type_ =
  let r = { e; ctx; kit; token; withhold } in
  let source = if domain then source else unquoted_source r source in
  try
    match Term.spine_view [] source with
    | Term.Con _, _ -> Some (field r source type_)
    | Term.Def id, terms when shows_name ~domain e id ->
        Some (definition ~domain r id terms)
    | _ -> None
  with Unavailable -> None

(* The environment whose first cell is the variable [index] of [env]. *)
let rec cell core index env =
  Term.tick core;
  match env with
  | _ :: _ when index = 0 -> env
  | _ :: rest -> cell core (index - 1) rest
  | [] -> raise Unavailable

(* The index at which [env] shares the cell that [wanted] begins with. *)
let lexical_index core wanted env =
  let rec find index = function
    | [] -> None
    | _ :: rest as env ->
        Term.tick core;
        if env == wanted then Some index else find (index + 1) rest
  in
  find 0 env

(* A helper's inferred argument can select a single caller cell. Follow only
   an exact projection before rebasing. Other cells in the spine need not
   have any captured syntax. *)
let selected_argument core meta arguments =
  let count = List.length arguments in
  let rec project remaining = function
    | Term.Lam (_, body) when remaining > 0 ->
        Term.tick core;
        project (remaining - 1) body
    | Term.Var i when remaining = 0 && i >= 0 && i < count -> (
        match List.nth arguments (count - 1 - i) with
        | Term.Var _ as variable -> Some variable
        | _ -> None)
    | _ -> None
  in
  match core.Term.metas.(meta).solution with
  | Some (Term.VLam (_, { env = []; body })) -> project (count - 1) body
  | _ -> None

(* The body of [operand] in the context of [r]. A lifted let can carry the
   tactic hole among its unused captures, so it is substituted before its
   lexical cells are looked up. *)
let rebase r (operand : Term.closure) =
  let { e; ctx; token; _ } = r in
  let core = e.Session.core in
  let expand head arguments =
    match head with
    | Term.Meta meta
      when arguments <> [] && not (List.mem_assoc meta e.unquoted) ->
        selected_argument core meta arguments
    | Term.Def id when Session.Ids.mem e.session.let_values id ->
        Some (Solved.let_body e token id arguments)
    | _ -> None
  in
  (* [offset] counts target binders outside a substituted operand. *)
  let rec move offset (operand : Term.closure) =
    Terms.map_variables ~expand core
      (fun bound index ->
        let binding = cell core index operand.env in
        match lexical_index core binding ctx.Context.env with
        | Some index -> Term.var (offset + bound + index)
        | None -> (
            match Eval.captured_binding core binding with
            | Some captured -> move (offset + bound) captured
            | None -> raise Unavailable))
      operand.body
  in
  move 0 operand

let closed term = not (Term.free_in_prefix max_int term)

let reflect_operand ?(domain = false) ~withhold e ctx kit token
    (operand : Term.closure) type_ =
  let r = { e; ctx; kit; token; withhold } in
  let core = e.Session.core in
  let originally_closed = closed operand.body in
  let depth = Term.depth core in
  Fun.protect
    ~finally:(fun () -> Term.restore_depth core depth)
    (fun () ->
      try
        Kit.when_supported (fun () ->
            let body =
              if originally_closed then operand.body else rebase r operand
            in
            try
              let term = recorded r body in
              if originally_closed && not (closed term) then None
              else reflect_recorded r term type_
            with Session.Error diagnostic when Kit.refused diagnostic ->
              reflect_fields e ctx kit token ~withhold ~domain body
                (Lazy.force type_))
      with Unavailable -> None)
