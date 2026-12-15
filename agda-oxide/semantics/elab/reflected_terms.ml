module Values = Reflection_values

let telescope_names = Reflected_clauses.telescope_names

(* A reflected term as a term of type [expected] in [ctx], checked by the
   elaborator as Agda checks the abstract syntax it unquotes to. *)
let rec unreflect ?(infer = false) (r : Values.run) ctx value expected =
  let e = r.e and kit = r.kit in
  Core.tick e.Session.core;
  let typed term type_ =
    Session.unify e ctx r.token type_ expected;
    term
  in
  match Values.view r value with
  | Core.VDef (id, [ Core.EApp key ]) when id = Core.erased -> (
      let key = Core.force_operand r.e.Session.core key in
      match Values.view r key with
      | Core.VLit (Core.Metavariable key) when Option.is_some r.clause -> (
          (* A projection-only clause can replay a quotation in its
             original context. Reflect and check the term again, without
             exposing its normalized shape to the metaprogram. *)
          let refuse () =
            Session.unsupported e r.token
              "a withheld term in a generated clause"
          in
          match (r.clause, Hashtbl.find_opt r.stand_ins key) with
          | ( Some { slots = [||]; _ },
              Some
                ( term,
                  type_,
                  _,
                  (Values.Original_context | Values.Inferred_hole) ) )
            when ctx.Context.env == r.origin.env -> (
              let type_ = lazy (Session.eval e ctx (Lazy.force type_)) in
              let reflect () =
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
              match reflect () with
              | Some reflected ->
                  unreflect r ctx (Session.eval e ctx reflected) expected
              | None -> refuse ())
          | _ -> refuse ())
      | Core.VLit (Core.Metavariable key) when Hashtbl.mem r.stand_ins key -> (
          (* Like a reflected term, it is read by de Bruijn index in the
             context where it is unquoted. *)
          let term, type_, level, origin = Hashtbl.find r.stand_ins key in
          let at term =
            if
              level > ctx.level
              && Core.free_in_range ctx.level (level - ctx.level) term
            then raise (Values.Failed "a reflected variable is out of scope");
            let env =
              List.init level (fun index ->
                  let target = ctx.level - 1 - index in
                  {
                    Core.operand_raw =
                      (if target >= 0 then Core.VRigid (target, [])
                       else Core.VDef (Core.erased, []));
                  })
            in
            Core.eval e.core env term
          in
          let value = at term in
          match (origin, Core.force e.core expected) with
          | Values.Inferred_hole, (Core.VSort _ as sort)
            when ctx.env == r.origin.env
                 &&
                 match Core.force e.core value with
                 | Core.VFlex _ -> true
                 | _ -> false ->
              (* An inferred macro result need not have a known sort yet.
                 Use the sort checked on the other side, including Setω,
                 and check the solution just like a typed hole. *)
              Metas.expect_meta_type e ctx r.token value sort;
              Session.quote e ctx value
          | _ -> typed (Session.quote e ctx value) (at (Lazy.force type_)))
      | value -> Values.non_canonical r ~value "term")
  | Core.VCon (id, [ index; spine ]) when id = kit.var -> (
      let index = Core.force_operand r.e.Session.core index in
      let spine = Core.force_operand r.e.Session.core spine in
      match Values.variable r ctx (Values.natural r index) with
      | Some index ->
          apply ~infer r ctx (Core.var index) (List.nth ctx.types index) spine
            expected
      | None -> raise (Values.Failed "a reflected variable is out of scope"))
  | Core.VCon (id, [ defined; spine ]) when id = kit.def ->
      let defined = Core.force_operand r.e.Session.core defined in
      let spine = Core.force_operand r.e.Session.core spine in
      let id = Values.name r defined in
      if id = e.session.set_id then
        let arguments = List.map (argument r) (Values.items r spine) in
        let term, type_ =
          Heads.sort_application ~check:Expression.check_tree e ctx r.token
            Session.Set_name arguments
        in
        typed term type_
      else (
        (match (Core.global e.core id).Core.definition with
        | Core.Constructor _ ->
            raise (Values.Failed "def applied to a constructor")
        | Core.Primitive (Core.Kan _) ->
            (* Its side condition is checked only for written applications. *)
            Session.unsupported e r.token
              "a cubical Kan operation in a reflected term"
        | _ -> ());
        let term, type_ =
          Session.global_reference e ctx id
            (Quotation.free_parameters e { kit with outer = ctx.level } id)
        in
        apply ~infer r ctx term type_ spine expected)
  | Core.VCon (id, [ constructor; spine ]) when id = kit.con -> (
      let constructor = Core.force_operand r.e.Session.core constructor in
      let spine = Core.force_operand r.e.Session.core spine in
      let id = Values.name r constructor in
      match (Core.global e.core id).Core.definition with
      | Core.Constructor _ ->
          Heads.check_constructor ~apply:Expression.apply_arguments
            ~check:Expression.check_argument e ctx r.token
            ~use:(Session.Written_use r.token) [ id ]
            (List.map (argument r) (Values.items r spine))
            expected
      | _ ->
          raise (Values.Failed "con applied to a name that is no constructor"))
  | Core.VCon (id, [ visibility_value; abstraction ]) when id = kit.lam -> (
      let visibility_value =
        Core.force_operand r.e.Session.core visibility_value
      in
      let abstraction = Core.force_operand r.e.Session.core abstraction in
      let visibility = Values.visibility r visibility_value in
      match (Core.force e.core expected, Values.view r abstraction) with
      | Core.VPi (binder, domain, closure), _
        when binder.Core.visibility <> visibility
             && binder.visibility <> Core.Explicit ->
          (* A hidden lambda is inserted, as for written lambdas. *)
          let inner = Session.bind e ctx "" binder domain in
          Core.Lam
            ( binder,
              unreflect
                { r with inserted = ctx.level :: r.inserted }
                inner value
                (Core.instantiate e.core closure (Core.VRigid (ctx.level, [])))
            )
      | Core.VPi (binder, domain, closure), Core.VCon (_, [ text; body ])
        when binder.Core.visibility = visibility ->
          let text = Core.force_operand r.e.Session.core text in
          let body = Core.force_operand r.e.Session.core body in
          let binder = { binder with Core.name = Values.text_of r text } in
          let inner = Session.bind e ctx binder.Core.name binder domain in
          Core.Lam
            ( binder,
              unreflect r inner body
                (Core.instantiate e.core closure (Core.VRigid (ctx.level, [])))
            )
      | _, Core.VCon (_, [ text; _ ]) ->
          (* Agda's [checkLambda] without a usable target type: the lambda
             has a function type of new metavariables, which must equal the
             expected type. *)
          let text = Core.force_operand r.e.Session.core text in
          let type_in inner =
            Metas.typed_meta e inner r.token
              (Core.VSort
                 (Sizes.open_sort e (Metas.fresh_universe_level e inner)))
          in
          let binder =
            { (Core.explicit (Values.text_of r text)) with Core.visibility }
          in
          let domain = type_in ctx in
          let codomain =
            type_in
              (Session.bind e ctx binder.Core.name binder
                 (Session.eval e ctx domain))
          in
          let function_type =
            Session.eval e ctx (Core.Pi (binder, domain, codomain))
          in
          Session.unify e ctx r.token function_type expected;
          unreflect r ctx value function_type
      | _, value -> Values.non_canonical r ~value "abstraction")
  | Core.VCon (id, [ _; _ ]) when id = kit.pi ->
      let term, sort = type_of r ctx value in
      typed term (Core.VSort sort)
  | Core.VCon (id, [ sort ]) when id = kit.sort -> (
      let sort = Core.force_operand r.e.Session.core sort in
      match Values.view r sort with
      | Core.VCon (id, [ level ]) when id = kit.sort_set ->
          let level = Core.force_operand r.e.Session.core level in
          let level = unreflect r ctx level (Core.VDef (Core.level_type, [])) in
          typed (Core.Sort (Core.Universe level))
            (Core.VSort
               (Core.VUniverse
                  (Core.level_successor e.core (Session.eval e ctx level))))
      | Core.VCon (id, [ number ]) when id = kit.sort_lit ->
          let number = Core.force_operand r.e.Session.core number in
          let number = Values.natural r number in
          let rec level count =
            if count = 0 then Core.Def Core.level_zero
            else Core.App (Core.Def Core.level_suc, level (count - 1))
          in
          if number > 1_000_000 then
            raise (Core.Resource_exhausted Core.Literal);
          typed
            (Core.Sort (Core.Universe (level number)))
            (Core.VSort (Core.VUniverse (Core.VLevel (number + 1, []))))
      | _ -> Session.unsupported e r.token "unquoting this sort")
  | Core.VCon (id, [ literal ]) when id = kit.lit -> (
      let literal = Core.force_operand r.e.Session.core literal in
      let literal_type builtin_name =
        Core.VDef (Values.need e r.token builtin_name, [])
      in
      match Values.view r literal with
      | Core.VCon (id, [ value ]) -> (
          let value = Core.force_operand r.e.Session.core value in
          match Values.view r value with
          | Core.VLit ((Core.Nat _ | Core.Wide_nat _) as literal)
            when id = kit.literal_nat ->
              typed (Core.Lit literal) (literal_type "NATURAL")
          | Core.VLit (Core.Text _ as literal) when id = kit.literal_string ->
              typed (Core.Lit literal) (literal_type "STRING")
          | Core.VLit (Core.Character _ as literal) when id = kit.literal_char
            ->
              typed (Core.Lit literal) (literal_type "CHAR")
          | Core.VLit (Core.Name _ as literal) when id = kit.literal_name ->
              typed (Core.Lit literal) (literal_type "QNAME")
          | Core.VLit (Core.Float _ as literal) when id = kit.literal_float ->
              typed (Core.Lit literal) (literal_type "FLOAT")
          (* Agda 2.8.0 fails internally on a reflected word literal. *)
          | _
            when not
                   (id = kit.literal_nat || id = kit.literal_float
                  || id = kit.literal_string || id = kit.literal_char
                  || id = kit.literal_name) ->
              Session.unsupported e r.token "unquoting this literal"
          | value -> Values.non_canonical r ~value "literal")
      | value -> Values.non_canonical r ~value "literal")
  | Core.VCon (id, [ meta; spine ]) when id = kit.meta -> (
      let meta = Core.force_operand r.e.Session.core meta in
      let spine = Core.force_operand r.e.Session.core spine in
      let hole =
        match (Values.view r meta, Values.items r spine) with
        | Core.VLit (Core.Metavariable meta), [] ->
            Session.Generated.find_opt meta !(r.holes)
        | _ -> None
      in
      match hole with
      | Some (term, type_, env) when env == ctx.env -> typed term type_
      | _ ->
          Session.unsupported e r.token
            "unquoting a metavariable other than the hole of the tactic")
  | Core.VCon (id, []) when id = kit.unknown ->
      Metas.typed_meta e ctx r.token expected
  | Core.VCon (id, [ clauses; spine ]) when id = Lazy.force r.pattern_lambda ->
      let clauses = Core.force_operand r.e.Session.core clauses in
      let spine = Core.force_operand r.e.Session.core spine in
      pattern_lambda r ctx (Values.items r clauses) (Values.items r spine)
        expected
  | value -> Values.non_canonical r ~value "term"

(* Unapplied reflected lambdas use the same clause checks as written ones. *)
and pattern_lambda (r : Values.run) ctx clauses spine expected =
  let e = r.e in
  let absurd_clause = Values.need e r.token "AGDACLAUSEABSURD"
  and absurd_pattern = Values.need e r.token "AGDAPATABSURD" in
  match (List.map (Values.view r) clauses, spine) with
  | [ Core.VCon (clause, [ _; patterns ]) ], [] when clause = absurd_clause -> (
      let patterns = Core.force_operand r.e.Session.core patterns in
      match List.map (Values.view r) (Values.items r patterns) with
      | [ Core.VCon (arg, [ info; pattern ]) ] when arg = r.kit.arg -> (
          let info = Core.force_operand r.e.Session.core info in
          let pattern = Core.force_operand r.e.Session.core pattern in
          match Values.view r pattern with
          | Core.VCon (id, [ _ ]) when id = absurd_pattern ->
              let absurd =
                { (Values.placeholder r.token) with form = Parse.Absurd }
              in
              let pattern =
                match Values.argument_info r info with
                | Core.Explicit -> absurd
                | Core.Implicit -> { absurd with form = Parse.Braces absurd }
                | Core.Instance ->
                    { absurd with form = Parse.Double_braces absurd }
              in
              (* A written [λ { () }]: it waits for its domain as Agda's
                 postponed lambda does. *)
              Expression.check e ctx
                {
                  absurd with
                  form =
                    Parse.Ext_lambda
                      ( None,
                        [
                          {
                            patterns = [ pattern ];
                            body = None;
                            local_where = None;
                          };
                        ] );
                }
                expected
          | _ ->
              Session.unsupported e r.token
                "unquoting a pattern-matching lambda")
      | _ -> Session.unsupported e r.token "unquoting a pattern-matching lambda"
      )
  | Core.VCon (clause, [ _; patterns; _ ]) :: _, []
    when clause = Values.need e r.token "AGDACLAUSECLAUSE"
         && ctx.Context.env == r.origin.env
         && Option.is_none r.clause
         && (match Core.force e.core expected with
            | Core.VPi _ -> true
            | _ -> false)
         &&
         match Values.items r (Core.force_operand e.core patterns) with
         | [] -> false
         | first :: _ ->
             Option.is_none
               (Values.projection r (Values.need e r.token "AGDAPATPROJ") first)
    ->
      (* Reconstruct ordinary clauses in the tactic's original context.
         The compiler owns coverage, index refinement and dot checks.
         It must consume the generated callbacks before we leave scope. *)
      if !(r.catching) > 0 then
        Session.unsupported e r.token "a pattern lambda inside catchTC";
      let saved = e.Session.generated in
      Fun.protect ~finally:(fun () -> e.generated <- saved) @@ fun () ->
      let generation = Lazy.force r.generation in
      let node value =
        match clause_node r generation value with
        | ([], []), node when node.Session.patterns <> [] -> node
        | _ ->
            Session.unsupported e r.token "unquoting a pattern-matching lambda"
      in
      let nodes = List.map node clauses in
      e.auxiliaries <- e.auxiliaries + 1;
      let name = Printf.sprintf "λ-%d" e.auxiliaries in
      let id =
        Session.add_function e ctx name
          (Core.quote_signature e.core ctx.level expected)
      in
      (* The enclosing declaration owns the tactic's hole. It is still
         open until [unify] receives the compiled function. *)
      Definitions.define_function ~defer_metas:true e ctx id r.token nodes;
      (match (Core.global e.core id).Core.definition with
      | Core.Function { Core.tree = Some _; _ } -> ()
      | _ ->
          Session.unsupported e r.token "a postponed reflected pattern lambda");
      fst (Session.global_reference e ctx id ctx.level)
  | (_ :: _ as clauses), [] ->
      (* Projection-only lambdas need the copattern planner. A field may
         depend on another or belong to a record without eta. *)
      let refuse () =
        Session.unsupported e r.token "unquoting a pattern-matching lambda"
      in
      let clause = Values.need e r.token "AGDACLAUSECLAUSE" in
      let proj = Values.need e r.token "AGDAPATPROJ" in
      let fields = function
        | Core.VCon (id, [ telescope; patterns; body ])
          when let telescope = Core.force_operand r.e.Session.core telescope in
               id = clause && Values.items r telescope = [] ->
            let patterns = Core.force_operand r.e.Session.core patterns in
            let body = Core.force_operand r.e.Session.core body in
            let field arg =
              match Values.projection r proj arg with
              | Some id -> (id, [])
              | None -> refuse ()
            in
            let path = List.map field (Values.items r patterns) in
            if path = [] then refuse ();
            (path, body)
        | _ -> refuse ()
      in
      let clauses = List.map fields clauses in
      if !(r.catching) > 0 then
        Session.unsupported e r.token "a copattern lambda inside catchTC";
      (* There are no telescope entries. Keep the exact ambient context,
         including any enclosing clause's de Bruijn numbering. Scope the
         callbacks to this auxiliary, even when checking a field fails. *)
      let saved = e.Session.generated in
      Fun.protect ~finally:(fun () -> e.generated <- saved) @@ fun () ->
      let register key (path, body) =
        let check inner domain =
          if inner.Context.env != ctx.Context.env then refuse ();
          unreflect r inner body domain
        in
        e.generated <-
          Session.Generated.add key (Session.Generated_term check) e.generated;
        ( ([], path),
          Some { (Values.placeholder r.token) with form = Parse.Generated key }
        )
      in
      e.auxiliaries <- e.auxiliaries + 1;
      let name = Printf.sprintf "λ-%d" e.auxiliaries in
      let id = Session.add_function e ctx name (Session.quote e ctx expected) in
      Values.define_projected r ctx id name (List.mapi register clauses);
      fst (Session.global_reference e ctx id ctx.level)
  | _ -> Session.unsupported e r.token "unquoting a pattern-matching lambda"

(* A dependent product can live in Setω even when both sides have
   finite levels. Compute its sort before checking any enclosing type. *)
and type_of (r : Values.run) ctx value =
  let e = r.e and kit = r.kit in
  match Values.view r value with
  | Core.VCon (id, [ domain; codomain ]) when id = kit.pi -> (
      let domain = Core.force_operand r.e.Session.core domain in
      let codomain = Core.force_operand r.e.Session.core codomain in
      match (Values.view r domain, Values.view r codomain) with
      | Core.VCon (_, [ info; domain ]), Core.VCon (_, [ text; codomain ]) ->
          let info = Core.force_operand r.e.Session.core info in
          let domain = Core.force_operand r.e.Session.core domain in
          let text = Core.force_operand r.e.Session.core text in
          let codomain = Core.force_operand r.e.Session.core codomain in
          let binder =
            {
              Core.name = Values.text_of r text;
              Core.visibility = Values.argument_info r info;
              Core.irrelevant = false;
              Core.erased = false;
              Core.tactic = None;
              Core.transport_levels = Core.Unknown_levels;
            }
          in
          let domain, domain_sort = type_of r ctx domain in
          let inner =
            Session.bind e ctx binder.Core.name binder
              (Session.eval e ctx domain)
          in
          let codomain, codomain_sort = type_of r inner codomain in
          let sort =
            try
              Core.pi_sort e.Session.core ctx.Context.level domain_sort
                codomain_sort
            with Core.Invalid_function_sort ->
              raise
                (Values.Failed
                   (Metas.function_sort_error e ctx domain_sort codomain_sort))
          in
          (Core.Pi (binder, domain, codomain), sort)
      | _ -> Values.non_canonical r "function type")
  | Core.VCon (id, _) when id = kit.def -> (
      (* A descriptor such as [Desc ℓ a b] lives in Setω. Check the
         application before choosing its sort, as for a written type. *)
      let expected = Session.eval e ctx (Session.fresh_meta e ctx) in
      let term = unreflect r ctx value expected in
      match Core.force e.core expected with
      | Core.VSort sort -> (term, sort)
      | Core.VFlex _ ->
          let sort = Sizes.open_sort e (Metas.fresh_universe_level e ctx) in
          Session.unify e ctx r.token expected (Core.VSort sort);
          (term, sort)
      | Core.VBlocked _ ->
          Session.unsupported e r.token "a blocked reflected sort"
      | other ->
          raise (Values.Failed (Session.show e ctx other ^ " is not a sort")))
  | _ ->
      let level =
        Metas.typed_meta e ctx r.token (Core.VDef (Core.level_type, []))
      in
      let sort = Core.VUniverse (Session.eval e ctx level) in
      (unreflect r ctx value (Core.VSort sort), sort)

and argument (r : Values.run) value =
  match Values.view r value with
  | Core.VCon (id, [ info; item ]) when id = r.kit.arg ->
      let info = Core.force_operand r.e.Session.core info in
      let item = Core.force_operand r.e.Session.core item in
      {
        Operators.arg_visibility = Values.argument_info r info;
        arg_name = None;
        arg_tree = Mixfix.Leaf (stand_in r item);
        arg_binders = [];
        arg_checker = Some (fun ctx expected -> unreflect r ctx item expected);
      }
  | value -> Values.non_canonical r ~value "argument"

(* What the application checker sees of a reflected argument: a
   pattern-matching lambda is a lambda, which it checks once the arguments
   after it have settled its domain, as Agda postpones it; anything else is
   an underscore. *)
and stand_in (r : Values.run) item =
  match Values.view r item with
  | Core.VCon (id, _) when id = Lazy.force r.pattern_lambda ->
      { (Values.placeholder r.token) with form = Parse.Ext_lambda (None, []) }
  | _ -> Values.placeholder r.token

and apply ~infer (r : Values.run) ctx term type_ spine expected =
  let arguments = List.map (argument r) (Values.items r spine) in
  if infer then (
    (* inferType preserves trailing implicit binders. Only insert the
       arguments needed to reach a supplied operand. *)
    let term, type_ =
      Expression.apply_arguments r.e ctx r.token term type_ arguments
    in
    Session.unify r.e ctx r.token type_ expected;
    term)
  else
    Heads.check_application ~check:Expression.check_argument
      ~apply:Expression.apply_arguments r.e ctx r.token term type_ arguments
      expected

(* A pattern lambda can contain another reflected term in its clause body. *)
and clause_node (r : Values.run) generation value =
  Reflected_clauses.clause_node ~unreflect r generation value
