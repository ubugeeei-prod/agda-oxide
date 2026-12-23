(* The type argument that a macro infers from its last explicit argument, as
   the argument's binder or annotation wrote it. *)

(* A macro's last explicit argument can determine the immediately
   preceding hidden type. Require this dependency in its signature. *)
let takes_inferred_type core fn =
  let rec consumes arguments signature =
    Term.tick core;
    match (arguments, signature) with
    | ( [],
        Term.Pi
          ( { visibility = Term.Implicit; _ },
            _,
            Term.Pi ({ visibility = Term.Explicit; _ }, Term.Var 0, Term.Pi _)
          ) ) ->
        true
    | _ :: rest, Term.Pi (_, _, body) -> consumes rest body
    | _ -> false
  in
  match Term.spine_view [] fn with
  | Term.Def id, arguments when id >= 0 ->
      consumes arguments (Term.global core id).type_
  | _ -> false

let is_solved core term =
  match Term.spine_view [] term with
  | Term.Meta meta, _ -> Term.meta_solved core meta
  | _ -> false

(* The checked domain of an unsplit clause argument, if it is a product.
   Module parameters precede the exposed slots in the signature. *)
let clause_domain (e : Session.state) (ctx : Session.ctx) index =
  let core = e.core in
  let slot = ctx.level - 1 - index in
  match e.clause_source with
  | This p
    when p.owner >= 0 && p.ctx.env == ctx.env && slot >= p.flexible
         && p.boundaries = []
         && Argument_goals.direct_slots p -> (
      let signature = (Term.global core p.owner).type_ in
      match Quotation.signature_in_context core ctx slot signature with
      | Some (Term.Pi (_, (Term.Pi _ as domain), _)) -> Some domain
      | _ -> None)
  | _ -> None

(* The type that annotates the only binder of a written lambda, if it is the
   name of a type that no variable shadows. *)
let rec annotation (e : Session.state) ctx (expr : Parse.expr) =
  Term.tick e.core;
  match expr.form with
  | Parse.Paren inner -> annotation e ctx inner
  | Parse.Lambda
      ( [
          {
            type_ = Some ({ form = Parse.Ident; _ } as name);
            pattern = None;
            visibility = Explicit;
            _;
          };
        ],
        _ )
    when name.first = name.last
         && Context.lookup ctx (Session.text e name.first) < 0 -> (
      match Session.find_entity e name with
      | Some (Session.Global { id; _ }) when id >= 0 -> (
          match (Term.global e.core id).type_ with
          | Term.Sort _ -> Some (Term.Def id)
          | _ -> None)
      | _ -> None)
  | _ -> None

(* The type of a lambda with the given [binder] and [domain] that returns the
   variable [index] of its context. *)
let constant_type (e : Session.state) (ctx : Session.ctx) binder domain index =
  let cell = Context.drop index ctx.env in
  match List.assq_opt cell e.parameter_domains with
  | Some source when source.env == List.tl cell ->
      let codomain =
        Quotation.map_variables ~lambda_annotations:true e.core
          (fun bound variable -> Term.var (bound + variable + index + 2))
          source.body
      in
      Some (Term.Pi (binder, domain, codomain))
  | _ -> None

(* For quotations of an inferred product, preserve the written names
   and applications after checking conversion to the solved type. *)
let inferred_argument (e : Session.state) (ctx : Session.ctx) token arguments
    tactic =
  let core = e.core in
  let is_captured fn index =
    index < ctx.level
    && (not (Eval.rewriting_active core))
    && takes_inferred_type core fn
    && Quotation.variable_slot core ctx.level ctx.env index
  in
  let written fn inferred argument (expr : Parse.expr) =
    match (expr.form, argument) with
    | Parse.Ident, Term.Var index when index >= 0 && is_captured fn index ->
        if is_solved core inferred then clause_domain e ctx index else None
    | _, Term.Lam (({ visibility = Term.Explicit; _ } as binder), Term.Var index)
      when index > 0 && is_captured fn (index - 1) -> (
        match annotation e ctx expr with
        | Some domain when is_solved core inferred ->
            constant_type e ctx binder domain (index - 1)
        | _ -> None)
    | _ -> None
  in
  let same_type inferred type_ =
    Unify.convertible core ctx.level
      (Session.eval e ctx inferred)
      (Session.eval e ctx type_)
  in
  match (arguments, tactic) with
  | ( [ { Operators.arg_tree = Mixfix.Leaf expr; _ } ],
      Term.App (Term.App (fn, inferred), argument) ) -> (
      let source =
        Option.bind (written fn inferred argument expr) (fun type_ ->
            Quotation.when_supported (fun () ->
                Quotation.macro_source e token ctx.level ctx.env type_))
      in
      match source with
      | Some type_ when same_type inferred type_ ->
          Term.App (Term.App (fn, type_), argument)
      | _ -> tactic)
  | _ -> tactic
