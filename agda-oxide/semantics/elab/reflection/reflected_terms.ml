(* Reflected syntax as checked terms: the elaborator checks what a metaprogram
   built as it checks written terms. *)

module Values = Reflection_values
module Leaves = Reflected_leaves

(* A dot in a freshName hint does not change its enclosing module. *)
let free_parameters (r : Tc_run.t) (ctx : Session.ctx) id =
  let count = r.origin.level in
  if
    count > 0 && ctx.level >= count && Lazy.is_val r.generation
    && Hashtbl.mem (Lazy.force r.generation).definable id
    && Session.Ids.find_opt r.e.session.module_parameters id = Some count
  then count
  else Quotation.free_parameters r.e { r.kit with outer = ctx.level } id

(* A sole absurd clause needs only its domain. Inspect the raw spine
   without forcing an operand while planning the application. *)
let is_sole_absurd (r : Tc_run.t) (clauses : Term.operand) =
  match clauses.operand_raw with
  | Term.VCon (cons, [ rest; first ]) when cons = r.kit.cons -> (
      match (first.operand_raw, rest.operand_raw) with
      | Term.VCon (clause, _), Term.VCon (nil, []) ->
          nil = r.kit.nil && clause = Values.need r.e r.token "AGDACLAUSEABSURD"
      | _ -> false)
  | _ -> false

(* A reflected term as a term of type [expected] in [ctx], checked by the
   elaborator as Agda checks the abstract syntax it unquotes to. With
   [infer], trailing hidden binders stay in the inferred type. *)
let rec unreflect ?(infer = false) (r : Tc_run.t) ctx value expected =
  let e = r.e and kit = r.kit in
  let force = Eval.force_operand e.core in
  Term.tick e.core;
  match Values.view r value with
  | Term.VDef (id, [ Term.EApp key ]) when id = Term.erased -> (
      match Values.view r (force key) with
      | Term.VLit (Term.Metavariable key) when Option.is_some r.clause ->
          replayed_term r ctx key expected
      | Term.VLit (Term.Metavariable key) when Hashtbl.mem r.stand_ins key ->
          Leaves.withheld r ctx key expected
      | value -> Values.non_canonical r ~value "term")
  | Term.VCon (id, [ index; spine ]) when id = kit.var ->
      let index = force index in
      variable_term ~infer r ctx index (force spine) expected
  | Term.VCon (id, [ name; spine ]) when id = kit.def ->
      let name = force name in
      defined_term ~infer r ctx name (force spine) expected
  | Term.VCon (id, [ name; spine ]) when id = kit.con ->
      let name = force name in
      constructed_term r ctx name (force spine) expected
  | Term.VCon (id, [ visibility; abstraction ]) when id = kit.lam ->
      let visibility = force visibility in
      let abstraction = force abstraction in
      let visibility = Values.visibility r visibility in
      lambda_term r ctx value visibility (Values.view r abstraction) expected
  | Term.VCon (id, [ _; _ ]) when id = kit.pi ->
      let term, sort = type_of r ctx value in
      Leaves.conforms r ctx term (Term.VSort sort) expected
  | Term.VCon (id, [ sort ]) when id = kit.sort ->
      sort_term r ctx (force sort) expected
  | Term.VCon (id, [ value ]) when id = kit.lit ->
      Leaves.literal r ctx (force value) expected
  | Term.VCon (id, [ meta; spine ]) when id = kit.meta ->
      let meta = force meta in
      Leaves.hole r ctx value ~meta ~spine:(force spine) expected
  | Term.VCon (id, []) when id = kit.unknown ->
      Metas.typed_meta e ctx r.token expected
  | Term.VCon (id, [ clauses; spine ]) when id = Lazy.force r.pattern_lambda ->
      let clauses = force clauses in
      let spine = force spine in
      let clauses = Values.items r clauses in
      Reflected_lambdas.pattern_lambda ~unreflect r ctx clauses
        (Values.items r spine) expected
  | value -> Values.non_canonical r ~value "term"

and sort_term (r : Tc_run.t) ctx sort expected =
  let e = r.e and kit = r.kit in
  match Values.view r sort with
  | Term.VCon (id, [ level ]) when id = kit.sort_set ->
      let level =
        unreflect r ctx (Values.operand r level)
          (Term.VDef (Term.level_type, []))
      in
      let successor = Eval.level_successor e.core (Session.eval e ctx level) in
      Leaves.conforms r ctx (Term.Sort (Term.Universe level))
        (Term.VSort (Term.VUniverse successor)) expected
  | Term.VCon (id, [ number ]) when id = kit.sort_lit ->
      Leaves.sort r ctx (Values.operand r number) expected
  | _ -> Session.unsupported e r.token "unquoting this sort"

(* A projection-only clause can replay a quotation in its
   original context. Reflect and check the term again, without
   exposing its normalized shape to the metaprogram. *)
and replayed_term (r : Tc_run.t) (ctx : Session.ctx) key expected =
  let e = r.e and kit = r.kit in
  let refuse () =
    Session.unsupported e r.token "a withheld term in a generated clause"
  in
  let reflect term type_ =
    match Quotation.reflect_tc_term e ctx kit term type_ with
    | Some _ as result -> result
    | None ->
        (* The field type can determine implicit arguments of
           a quoted function. Read back those solutions before
           retrying, including paths solved by eta expansion. *)
        Session.unify e ctx r.token (Lazy.force type_) expected;
        (* Solving a type argument can fix its universe only
           when the solution's sort is checked. *)
        Metas.settle e;
        let term = Session.quote e ctx (Session.eval e ctx term) in
        Quotation.reflect_tc_term e ctx kit
          (Quotation.eta_contract ~paths:true e term)
          type_
  in
  match (r.clause, Hashtbl.find_opt r.stand_ins key) with
  | ( Some { slots = [||]; _ },
      Some (term, type_, _, (Tc_run.Original_context | Tc_run.Inferred_hole)) )
    when Tc_run.at_origin r ctx -> (
      let type_ = lazy (Session.eval e ctx (Lazy.force type_)) in
      match reflect term type_ with
      | Some reflected ->
          unreflect r ctx (Session.eval e ctx reflected) expected
      | None -> refuse ())
  | _ -> refuse ()

and variable_term ~infer (r : Tc_run.t) ctx index spine expected =
  let e = r.e in
  match Numbered_variables.variable r ctx (Values.natural r index) with
  | None -> Leaves.out_of_scope ()
  | Some index -> (
      Heads.relevant_use e ctx r.token index;
      let type_ = List.nth ctx.types index in
      match (Values.view r spine, Eval.force e.core expected) with
      | Term.VCon (nil, []), Term.VPi (binder, _, _)
        when nil = r.kit.nil && (not infer)
             && binder.visibility <> Term.Explicit
             && Unify.convertible e.core ctx.level type_ expected ->
          Term.var index
      | _ -> apply ~infer r ctx (Term.var index) type_ spine expected)

and defined_term ~infer (r : Tc_run.t) ctx name spine expected =
  let e = r.e in
  let id = Values.name r name in
  if id = e.session.set_id then
    let arguments = List.map (argument r) (Values.items r spine) in
    let term, type_ =
      Heads.sort_application ~check:Expression.check_tree e ctx r.token
        Session.Set_name arguments
    in
    Leaves.conforms r ctx term type_ expected
  else
    let transport =
      match (Term.global e.core id).Term.definition with
      | Term.Constructor _ ->
          raise (Tc_run.Failed "def applied to a constructor")
      | Term.Primitive (Term.Kan (Term.Transport, _)) -> true
      | Term.Primitive (Term.Kan _) ->
          Session.unsupported e r.token
            "a cubical Kan operation in a reflected term"
      | _ -> false
    in
    let term, type_ =
      Session.global_reference e ctx id (free_parameters r ctx id)
    in
    let checked = apply ~infer r ctx term type_ spine expected in
    if transport then Expression.check_kan_application e ctx r.token checked;
    checked

and constructed_term (r : Tc_run.t) ctx name spine expected =
  let e = r.e in
  let id = Values.name r name in
  match (Term.global e.core id).Term.definition with
  | Term.Constructor _ ->
      Heads.check_constructor ~apply:Expression.apply_arguments
        ~check:Expression.check_argument e ctx r.token
        ~use:(Session.Written_use r.token) [ id ]
        (List.map (argument r) (Values.items r spine))
        expected
  | _ -> raise (Tc_run.Failed "con applied to a name that is no constructor")

(* [value] is the whole lambda, for binders that have to be inserted first. *)
and lambda_term (r : Tc_run.t) (ctx : Session.ctx) value visibility abstraction
    expected =
  let e = r.e in
  let force = Eval.force_operand e.core in
  let fresh = Term.VRigid (ctx.level, []) in
  match (Eval.force e.core expected, abstraction) with
  | Term.VPi (binder, domain, closure), _
    when binder.visibility <> visibility && binder.visibility <> Term.Explicit
    ->
      (* A hidden lambda is inserted, as for written lambdas. *)
      let inner = Session.bind e ctx "" binder domain in
      let r = { r with inserted = ctx.level :: r.inserted } in
      let codomain = Eval.instantiate e.core closure fresh in
      Term.Lam (binder, unreflect r inner value codomain)
  | Term.VPi (binder, domain, closure), Term.VCon (_, [ text; body ])
    when binder.visibility = visibility ->
      let text = force text in
      let body = force body in
      let binder = { binder with name = Values.text_of r text } in
      let inner = Session.bind e ctx binder.name binder domain in
      let codomain = Eval.instantiate e.core closure fresh in
      Term.Lam (binder, unreflect r inner body codomain)
  | target, Term.VCon (_, [ text; body ]) -> (
      let name = Values.text_of r (force text) in
      let binder = { (Term.explicit name) with visibility } in
      match Session.path_type e target with
      | Some (_, family, x, y) when visibility = Term.Explicit ->
          let inner =
            Session.bind e ctx name binder (Session.interval_type e r.token)
          in
          let type_ = Eval.apply e.core family fresh in
          let body = unreflect r inner (force body) type_ in
          Expression.path_boundary e ctx r.token family body x y;
          Term.Lam (binder, body)
      | _ ->
          let type_ = Expression.open_lambda_type e ctx r.token binder in
          Session.unify e ctx r.token type_ expected;
          unreflect r ctx value type_)
  | _, value -> Values.non_canonical r ~value "abstraction"

(* A dependent product can live in Setω even when both sides have
   finite levels. Compute its sort before checking any enclosing type. *)
and type_of (r : Tc_run.t) ctx value =
  Session.erased_position r.e true (fun () -> type_in_context r ctx value)

and type_in_context (r : Tc_run.t) ctx value =
  let e = r.e and kit = r.kit in
  match Values.view r value with
  | Term.VCon (id, [ domain; codomain ]) when id = kit.pi ->
      let domain = Values.operand r domain in
      function_type r ctx domain (Values.operand r codomain)
  | Term.VCon (id, _) when id = kit.def -> defined_type r ctx value
  | _ ->
      let level =
        Metas.typed_meta e ctx r.token (Term.VDef (Term.level_type, []))
      in
      let sort = Term.VUniverse (Session.eval e ctx level) in
      (unreflect r ctx value (Term.VSort sort), sort)

and function_type (r : Tc_run.t) ctx domain codomain =
  let e = r.e in
  match (Values.view r domain, Values.view r codomain) with
  | Term.VCon (_, [ info; domain ]), Term.VCon (_, [ text; codomain ]) ->
      let info = Values.operand r info in
      let domain = Values.operand r domain in
      let text = Values.operand r text in
      let codomain = Values.operand r codomain in
      let visibility, erased = Values.argument_mode r info in
      let name = Values.text_of r text in
      let binder = { (Term.explicit name) with visibility; erased } in
      let domain, domain_sort = type_of r ctx domain in
      let inner = Session.bind e ctx name binder (Session.eval e ctx domain) in
      let codomain, codomain_sort = type_of r inner codomain in
      let sort =
        (* As for a written Pi, let a level metavariable escape the
           binder only by solving it to a level in the outer context.
           A rigid dependency still forces an infinite sort. *)
        try Metas.used_function_sort e ctx domain_sort codomain_sort
        with Term.Invalid_function_sort ->
          raise
            (Tc_run.Failed
               (Metas.function_sort_error e ctx domain_sort codomain_sort))
      in
      (Term.Pi (binder, domain, codomain), sort)
  | _ -> Values.non_canonical r "function type"

(* A descriptor such as [Desc ℓ a b] lives in Setω. Check the
   application before choosing its sort, as for a written type. *)
and defined_type (r : Tc_run.t) ctx value =
  let e = r.e in
  let expected = Session.eval e ctx (Session.fresh_meta e ctx) in
  let term = unreflect r ctx value expected in
  match Eval.force e.core expected with
  | Term.VSort sort -> (term, sort)
  | Term.VFlex _ ->
      let sort = Sizes.open_sort e (Metas.fresh_universe_level e ctx) in
      Session.unify e ctx r.token expected (Term.VSort sort);
      (term, sort)
  | Term.VBlocked _ -> Session.unsupported e r.token "a blocked reflected sort"
  | other -> raise (Tc_run.Failed (Session.show e ctx other ^ " is not a sort"))

and argument (r : Tc_run.t) value =
  match Values.view r value with
  | Term.VCon (id, [ info; item ]) when id = r.kit.arg ->
      let info = Values.operand r info in
      let item = Values.operand r item in
      {
        Operators.arg_visibility = fst (Values.argument_mode r info);
        arg_name = None;
        arg_tree = Mixfix.Leaf (stand_in r item);
        arg_binders = [];
        arg_checker = Some (fun ctx expected -> unreflect r ctx item expected);
      }
  | value -> Values.non_canonical r ~value "argument"

(* The written expression that a reflected argument stands for while its
   application is planned. *)
and stand_in (r : Tc_run.t) item =
  let hole = Generated_projections.placeholder r.token in
  match Values.view r item with
  | Term.VCon (id, [ clauses; _ ])
    when id = Lazy.force r.pattern_lambda && not (is_sole_absurd r clauses) ->
      { hole with form = Parse.Ext_lambda (None, []) }
  | _ -> hole

and apply ~infer (r : Tc_run.t) ctx term type_ spine expected =
  let items = Values.items r spine in
  let arguments = List.map (argument r) items in
  let preserve =
    infer
    ||
    match Eval.force r.e.core expected with
    | Term.VPi (binder, _, _) -> binder.visibility <> Term.Explicit
    | _ -> false
  in
  if preserve then (
    (* Both inferType and a polymorphic target can require the
       trailing hidden binders after the supplied arguments. *)
    let term, type_ =
      Expression.apply_arguments r.e ctx r.token term type_ arguments
    in
    Session.unify r.e ctx r.token type_ expected;
    term)
  else
    let term, type_ =
      if Options.cubical r.e.options = `None then (term, type_)
      else Path_applications.prepare_path r ctx term type_ expected items
    in
    Heads.check_application ~check:Expression.check_argument
      ~apply:Expression.apply_arguments r.e ctx r.token term type_ arguments
      expected

(* A pattern lambda can contain another reflected term in its clause body. *)
and clause_node (r : Tc_run.t) generation value =
  Reflected_clauses.clause_node ~outer:r.origin ~unreflect r generation value
