(* Agda's [quoteTerm]: a checked term as a value of the reflected [Term]
   type, built from the constructors that Agda.Builtin.Reflection binds. As
   in Agda's [Quote], solved metavariables are instantiated, lambdas are
   eta-contracted, variables keep their de Bruijn indices, and a
   constructor's parameters and a projection's record parameters become
   [unknown] arguments. *)

module Kit = Quotation_kit

let construct, list, arg = Kit.(construct, list, arg)

(* The leading [count] binders of a constructor's type, its parameters, and
   the type of its fields below them. *)
let rec skip e count type_ =
  match Eval.force e.Session.core type_ with
  | Term.VPi (binder, _, closure) when count > 0 ->
      let binders, type_ =
        skip e (count - 1) (Eval.instantiate e.core closure Kit.left_out)
      in
      (binder :: binders, type_)
  | type_ -> ([], type_)

(* A projected field can itself be a function whose binder visibility
   depends on the record parameters. Recover its type from the neutral
   receiver before the reflector replaces those parameters by unknown. *)
let projected_type ({ e; level; env; types; _ } : Kit.scope) projection =
  let core = e.Session.core in
  match Eval.force core (Eval.eval core env projection) with
  | Term.VRigid (slot, spine) when slot < level -> (
      match List.nth types (level - 1 - slot) with
      | None -> None
      | Some type_ ->
          Session.spine_type e type_ (Term.VRigid (slot, [])) (List.rev spine))
  | (Term.VDef (id, spine) | Term.VBlocked (id, spine, _))
    when id <> Term.erased ->
      Session.spine_type e (Term.global core id).Term.type_value
        (Eval.eval core [] (Term.Def id))
        (List.rev spine)
  | _ -> None

let name id = Term.Lit (Term.Name (Term.Defined_name id))

(* An [unknown] argument for each binder that no module parameter supplies. *)
let left_out_arguments kit free binders =
  List.map
    (fun binder -> arg kit binder (Term.Con kit.Kit.unknown))
    (Context.drop free binders)

let literal (kit : Kit.kit) literal =
  let constructor =
    match literal with
    | Term.Nat _ | Term.Wide_nat _ -> kit.literal_nat
    | Term.Word _ -> kit.literal_word
    | Term.Float _ -> kit.literal_float
    | Term.Character _ -> kit.literal_char
    | Term.Text _ -> kit.literal_string
    | Term.Name _ -> kit.literal_name
    | Term.Metavariable _ -> kit.literal_meta
  in
  construct kit.lit [ construct constructor [ Term.Lit literal ] ]

(* [expected] is the type of [term] where it is known; it gives the binders
   of lambdas. *)
let rec reflect (q : Kit.scope) term expected =
  let e = q.e and kit = q.kit in
  let core = e.Session.core in
  Term.tick core;
  let head, arguments = Term.spine_view [] term in
  match head with
  | Term.Meta meta when not (Term.meta_solved core meta) ->
      construct kit.meta
        [ Term.Lit (Term.Metavariable meta); list kit (spine q None arguments) ]
  | Term.Var index ->
      construct kit.var
        [
          Term.Lit (Term.Nat (Quotation_variables.reflected_index q index));
          list kit (spine q (List.nth q.types index) arguments);
        ]
  | Term.Def id -> definition q id arguments
  | Term.Con id -> constructor q id arguments
  | Term.Proj (record, _, projection) ->
      projected q head record projection arguments
  | Term.Lam (binder, body) when arguments = [] -> lambda q binder body expected
  | Term.Pi (binder, domain, codomain) when arguments = [] ->
      let domain_value = Eval.eval core q.env domain in
      construct kit.pi
        [
          arg kit binder (reflect q domain None);
          Kit.abstraction kit binder
            (reflect (Kit.under q (Some domain_value)) codomain None);
        ]
  | Term.Sort s when arguments = [] -> construct kit.sort [ sort q s ]
  | Term.Lit l when arguments = [] -> literal kit l
  | _ ->
      (* A redex: Agda's internal syntax never has one, so its reduct is
         reflected. *)
      reflect q (Eval.quote core q.level (Eval.eval core q.env term)) expected

and definition q id arguments =
  let e = q.e and kit = q.kit in
  let patterns =
    Option.bind e.Session.quoted_patterns (fun table ->
        Session.Ids.find_opt table id)
  in
  match (patterns, Session.Ids.find_opt e.session.fields id) with
  | Some patterns, _ ->
      Extended_lambdas.quote ~reflect e kit id arguments patterns
  | None, Some (record, _) ->
      let parameters = (Term.datatype_info e.core record).Term.parameters in
      let free = Kit.free_parameters e kit record in
      defined q id ~parameters ~free arguments
  | None, None ->
      let free = Kit.supplied_parameters e kit q.level id arguments in
      defined q id ~parameters:free ~free arguments

(* A definition with its first [parameters] arguments left out as
   [unknown], and the first [free] of those dropped. *)
and defined q id ~parameters ~free arguments =
  let type_ = (Term.global q.e.Session.core id).Term.type_value in
  construct q.kit.def
    [
      name id;
      list q.kit
        (Context.drop free
           (spine q ~left_out:parameters (Some type_) arguments));
    ]

and constructor q id arguments =
  let e = q.e and kit = q.kit in
  let info = Term.constructor_info e.Session.core id in
  let binders, type_ =
    skip e info.Term.parameters (Term.global e.core id).Term.type_value
  in
  let free = Kit.free_parameters e kit info.datatype in
  construct kit.con
    [
      name id;
      list kit
        (left_out_arguments kit free binders @ spine q (Some type_) arguments);
    ]

(* A projection of a value leaves out the record's parameters, which the
   reflection leaves out too. *)
and projected q head value projection arguments =
  let e = q.e and kit = q.kit in
  let core = e.Session.core in
  let record, _ = Session.Ids.find e.session.fields projection in
  let free = Kit.free_parameters e kit record in
  let binders, receiver =
    skip e (Term.datatype_info core record).Term.parameters
      (Term.global core projection).Term.type_value
  in
  let omitted = left_out_arguments kit free binders in
  let residual = if arguments = [] then None else projected_type q head in
  let applied =
    match residual with
    | None -> spine q (Some receiver) (value :: arguments)
    | Some _ -> spine q (Some receiver) [ value ] @ spine q residual arguments
  in
  construct kit.def [ name projection; list kit (omitted @ applied) ]

and lambda q binder body expected =
  let kit = q.kit and core = q.e.Session.core in
  let visibility, domain, codomain =
    match Option.map (Eval.force core) expected with
    | Some (Term.VPi (formal, domain, closure)) ->
        ( (if kit.instance_binders then formal.visibility
           else binder.Term.visibility),
          Some domain,
          Some (Eval.instantiate core closure (Term.VRigid (q.level, []))) )
    | _ -> (binder.visibility, None, None)
  in
  construct kit.lam
    [
      Term.Con (Kit.visibility kit visibility);
      Kit.abstraction kit binder (reflect (Kit.under q domain) body codomain);
    ]

(* The arguments of a head of type [type_]. A written projection supplies its
   record parameters: the syntax of the first [left_out] arguments stays
   hidden, but their values determine the binders after the receiver. *)
and spine q ?(left_out = 0) type_ = function
  | [] -> []
  | argument :: rest ->
      let core = q.e.Session.core in
      let binder, domain, next =
        match Option.map (Eval.force core) type_ with
        | Some (Term.VPi (binder, domain, closure)) ->
            let value = Eval.eval core q.env argument in
            (binder, Some domain, Some (Eval.instantiate core closure value))
        | _ -> (Term.explicit "_", None, None)
      in
      let reflected =
        if left_out > 0 then Term.Con q.kit.unknown
        else reflect q argument domain
      in
      arg q.kit binder reflected :: spine q ~left_out:(left_out - 1) next rest

(* A closed level is a number; any other is reflected as a term. Agda has no
   reflection of the strict and interval sorts. *)
and sort q = function
  | Term.Universe level ->
      leveled q ~closed:q.kit.sort_lit ~open_:q.kit.sort_set level
  | Term.Proposition level ->
      leveled q ~closed:q.kit.sort_prop_lit ~open_:q.kit.sort_prop level
  | Term.Omega number -> construct q.kit.sort_inf [ Term.Lit (Term.Nat number) ]
  | _ -> Term.Con q.kit.sort_unknown

and leveled q ~closed ~open_ level =
  let core = q.e.Session.core in
  match Eval.force core (Eval.eval core q.env level) with
  | Term.VLevel (number, []) -> construct closed [ Term.Lit (Term.Nat number) ]
  | _ -> construct open_ [ reflect q level None ]

let reflect e kit (ctx : Context.t) term expected =
  reflect (Kit.scope e kit ctx) term expected

(* [quoteTerm term] for a [term] of type [type_] checked in [ctx]. *)
let quote_term ?withhold e (ctx : Context.t) token term type_ =
  let kit = Kit.kit e token ~outer:ctx.level in
  let quote source =
    reflect e kit ctx (Eta_contraction.eta_contract e source) (Some type_)
  in
  let reflected =
    match withhold with
    | None ->
        quote
          (Solved_terms.instantiate ~read_back:true e token ctx.level ctx.env
             term)
    | Some withhold -> (
        match Solved_terms.macro_source e token ctx.level ctx.env term with
        | Some source -> quote source
        | None -> withhold ())
  in
  (reflected, Term.VDef (kit.term_type, []))
