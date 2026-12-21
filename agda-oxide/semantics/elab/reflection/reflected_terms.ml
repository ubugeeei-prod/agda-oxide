module Values = Reflection_values

let telescope_names, direct_slots =
  Reflected_clauses.(telescope_names, direct_slots)

(* A dot in a freshName hint does not change its enclosing module. *)
let free_parameters (r : Values.run) (ctx : Session.ctx) id =
  let n = r.origin.level in
  if
    n > 0 && ctx.level >= n && Lazy.is_val r.generation
    && Hashtbl.mem (Lazy.force r.generation).definable id
    && Session.Ids.find_opt r.e.session.module_parameters id = Some n
  then n
  else Quotation.free_parameters r.e { r.kit with outer = ctx.level } id

let restricted_path (r : Values.run) ctx term type_ =
  let e = r.e in
  let term = Quotation.path_domain ~builtin:true e ctx term in
  match Term.spine_view [] term with
  | Term.Def id, [ _; _; _; _ ] when Session.builtin e "PATHP" = Some id ->
      Option.map (Session.eval e ctx)
        (Quotation.reflect_tc_term ~operand:true e ctx r.kit term type_)
  | _ -> None

(* Keep syntax for the excluded head in its original context. *)
let partial_type (r : Values.run) ctx written type_ sort =
  let e = r.e in
  let keep sort (id, term) =
    Session.quote e ctx
      (Values.withhold_as
         (Values.Restricted_application (id, term))
         r ctx type_ sort)
  in
  match (r.excluded, Term.spine_view [] written) with
  | Values.Functions ids, (Term.Pi (_, _, body), [])
    when ctx.Context.env == r.origin.env ->
      Option.map (keep sort)
        (Reflected_clauses.open_product r ctx ids written body sort)
  | Values.Functions ids, (Term.Def id, args)
    when List.mem id ids && ctx.Context.env == r.origin.env ->
      (* Reading back the reduced goal loses the checked sort if
         the parameters of the written family are still open. *)
      let sort =
        lazy
          (let rec apply ty args =
             Term.tick e.core;
             match (Eval.force e.core ty, args) with
             | Term.VPi (_, _, body), arg :: rest ->
                 apply
                   (Eval.instantiate e.core body (Session.eval e ctx arg))
                   rest
             | (Term.VSort _ as result), [] -> result
             | _ -> Lazy.force sort
           in
           apply (Term.global e.core id).type_value args)
      in
      let withhold value domain =
        Session.quote e ctx (Values.withhold r ctx value (lazy domain))
      in
      Option.map
        (fun term -> keep sort (id, term))
        (Quotation.reflect_fields e ctx r.kit r.token ~withhold ~domain:true
           written type_)
  | _ -> None

let restricted_application (r : Values.run) ctx source ids =
  let e = r.e in
  match Values.view r source with
  | Term.VDef (id, [ Term.EApp key ])
    when id = Term.erased && ctx.Context.env == r.origin.env -> (
      match Eval.force_operand e.core key with
      | Term.VLit (Term.Metavariable key) -> (
          match Hashtbl.find_opt r.stand_ins key with
          | Some (_, _, _, Values.Restricted_application (id, term))
            when List.mem id ids ->
              Some (Session.eval e ctx term)
          | _ -> None)
      | _ -> None)
  | _ -> None

(* A product and an excluded function are in weak head form.
   Only use checked syntax here, never read back a reduced stand-in. *)
let restricted_syntax (r : Values.run) ctx checked type_ ids =
  let checked = Unify.instantiate_solved r.e.core ctx.Context.level checked in
  let e = r.e in
  let reflect t =
    Option.map (Session.eval e ctx)
      (Quotation.reflect_tc_term ~operand:true e ctx r.kit t (lazy type_))
  in
  match Term.spine_view [] checked with
  | Term.Pi _, [] -> reflect checked
  | Term.Def id, _
    when (Session.builtin e "PATH" = Some id
         || Session.builtin e "PATHP" = Some id)
         && Reflected_clauses.arithmetic e ids ->
      restricted_path r ctx checked (lazy type_)
  | Term.Def id, _ when List.mem id ids -> reflect checked
  | Term.Def id, args when ids <> [] ->
      Option.bind
        (Reflected_clauses.restricted_head e ctx.level ids id args)
        reflect
  | _ -> None

(* Resolve instance projections before a trial or an absurd split
   so termination checking retains the instance evidence. *)
let settle_tactic_instances (r : Values.run) =
  let e = r.e in
  match e.instance_obligations with
  | _ :: _ as pending when Option.is_none e.core.solution_trail ->
      (* Older goals may still need arguments of the surrounding expression.
         Only detach the contiguous prefix created at this tactic site. *)
      let rec prefix acc = function
        | (goal : Session.instance_obligation) :: rest
          when goal.instance_token = r.token && goal.instance_path == e.path ->
            Term.tick e.core;
            prefix (goal :: acc) rest
        | _ when acc = [] -> ()
        | earlier ->
            e.instance_obligations <- List.rev acc;
            Fun.protect
              ~finally:(fun () ->
                e.instance_obligations <- e.instance_obligations @ earlier)
              (fun () -> ignore (Metas.settle_instances e))
      in
      prefix [] pending
  | _ -> ()

(* A reflected term as a term of type [expected] in [ctx], checked by the
   elaborator as Agda checks the abstract syntax it unquotes to. *)
let rec unreflect ?(infer = false) (r : Values.run) ctx value expected =
  let e = r.e and kit = r.kit in
  Term.tick e.Session.core;
  let typed term type_ =
    Session.unify e ctx r.token type_ expected;
    term
  in
  match Values.view r value with
  | Term.VDef (id, [ Term.EApp key ]) when id = Term.erased -> (
      let key = Eval.force_operand r.e.Session.core key in
      match Values.view r key with
      | Term.VLit (Term.Metavariable key) when Option.is_some r.clause -> (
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
      | Term.VLit (Term.Metavariable key) when Hashtbl.mem r.stand_ins key -> (
          (* Like a reflected term, it is read by de Bruijn index in the
             context where it is unquoted. *)
          let term, type_, level, origin = Hashtbl.find r.stand_ins key in
          (match origin with
          | Values.Instance_body scope
            when not (Reflection_holes.equivalent r scope ctx) ->
              Session.unsupported e r.token
                "an instance body outside its binder"
          | _ -> ());
          let at term =
            if
              level > ctx.level
              && Term.free_in_range ctx.level (level - ctx.level) term
            then raise (Values.Failed "a reflected variable is out of scope");
            let env =
              List.init level (fun index ->
                  let target = ctx.level - 1 - index in
                  {
                    Term.operand_raw =
                      (if target >= 0 then Term.VRigid (target, [])
                       else Term.VDef (Term.erased, []));
                  })
            in
            Eval.eval e.core env term
          in
          let value = at term in
          match (origin, Eval.force e.core expected) with
          | Values.Inferred_hole, (Term.VSort _ as sort)
            when ctx.env == r.origin.env
                 &&
                 match Eval.force e.core value with
                 | Term.VFlex _ -> true
                 | _ -> false ->
              (* An inferred macro result need not have a known sort yet.
                 Use the sort checked on the other side, including Setω,
                 and check the solution just like a typed hole. *)
              Metas.expect_meta_type e ctx r.token value sort;
              Session.quote e ctx value
          | _ -> typed (Session.quote e ctx value) (at (Lazy.force type_)))
      | value -> Values.non_canonical r ~value "term")
  | Term.VCon (id, [ index; spine ]) when id = kit.var -> (
      let index = Eval.force_operand r.e.Session.core index in
      let spine = Eval.force_operand r.e.Session.core spine in
      match Values.variable r ctx (Values.natural r index) with
      | Some index -> (
          Heads.relevant_use e ctx r.token index;
          let ty = List.nth ctx.types index in
          match (Values.view r spine, Eval.force e.core expected) with
          | Term.VCon (nil, []), Term.VPi (b, _, _)
            when nil = kit.nil && (not infer)
                 && b.visibility <> Term.Explicit
                 && Unify.convertible e.core ctx.level ty expected ->
              Term.var index
          | _ -> apply ~infer r ctx (Term.var index) ty spine expected)
      | None -> raise (Values.Failed "a reflected variable is out of scope"))
  | Term.VCon (id, [ defined; spine ]) when id = kit.def ->
      let defined = Eval.force_operand r.e.Session.core defined in
      let spine = Eval.force_operand r.e.Session.core spine in
      let id = Values.name r defined in
      if id = e.session.set_id then
        let arguments = List.map (argument r) (Values.items r spine) in
        let term, type_ =
          Heads.sort_application ~check:Expression.check_tree e ctx r.token
            Session.Set_name arguments
        in
        typed term type_
      else
        let transport =
          match (Term.global e.core id).Term.definition with
          | Term.Constructor _ ->
              raise (Values.Failed "def applied to a constructor")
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
  | Term.VCon (id, [ constructor; spine ]) when id = kit.con -> (
      let constructor = Eval.force_operand r.e.Session.core constructor in
      let spine = Eval.force_operand r.e.Session.core spine in
      let id = Values.name r constructor in
      match (Term.global e.core id).Term.definition with
      | Term.Constructor _ ->
          Heads.check_constructor ~apply:Expression.apply_arguments
            ~check:Expression.check_argument e ctx r.token
            ~use:(Session.Written_use r.token) [ id ]
            (List.map (argument r) (Values.items r spine))
            expected
      | _ ->
          raise (Values.Failed "con applied to a name that is no constructor"))
  | Term.VCon (id, [ visibility_value; abstraction ]) when id = kit.lam -> (
      let visibility_value =
        Eval.force_operand r.e.Session.core visibility_value
      in
      let abstraction = Eval.force_operand r.e.Session.core abstraction in
      let visibility = Values.visibility r visibility_value in
      match (Eval.force e.core expected, Values.view r abstraction) with
      | Term.VPi (binder, domain, closure), _
        when binder.Term.visibility <> visibility
             && binder.visibility <> Term.Explicit ->
          (* A hidden lambda is inserted, as for written lambdas. *)
          let inner = Session.bind e ctx "" binder domain in
          Term.Lam
            ( binder,
              unreflect
                { r with inserted = ctx.level :: r.inserted }
                inner value
                (Eval.instantiate e.core closure (Term.VRigid (ctx.level, [])))
            )
      | Term.VPi (binder, domain, closure), Term.VCon (_, [ text; body ])
        when binder.Term.visibility = visibility ->
          let text = Eval.force_operand r.e.Session.core text in
          let body = Eval.force_operand r.e.Session.core body in
          let binder = { binder with Term.name = Values.text_of r text } in
          let inner = Session.bind e ctx binder.Term.name binder domain in
          Term.Lam
            ( binder,
              unreflect r inner body
                (Eval.instantiate e.core closure (Term.VRigid (ctx.level, [])))
            )
      | target, Term.VCon (_, [ text; body ]) -> (
          let name = Values.text_of r (Eval.force_operand e.core text) in
          let binder = { (Term.explicit name) with Term.visibility } in
          match Session.path_type e target with
          | Some (_, family, x, y) when visibility = Term.Explicit ->
              let inner =
                Session.bind e ctx name binder (Session.interval_type e r.token)
              in
              let ty = Eval.apply e.core family (Term.VRigid (ctx.level, [])) in
              let body =
                unreflect r inner (Eval.force_operand e.core body) ty
              in
              Expression.path_boundary e ctx r.token family body x y;
              Term.Lam (binder, body)
          | _ ->
              let ty = Expression.open_lambda_type e ctx r.token binder in
              Session.unify e ctx r.token ty expected;
              unreflect r ctx value ty)
      | _, value -> Values.non_canonical r ~value "abstraction")
  | Term.VCon (id, [ _; _ ]) when id = kit.pi ->
      let term, sort = type_of r ctx value in
      typed term (Term.VSort sort)
  | Term.VCon (id, [ sort ]) when id = kit.sort -> (
      let sort = Eval.force_operand r.e.Session.core sort in
      match Values.view r sort with
      | Term.VCon (id, [ level ]) when id = kit.sort_set ->
          let level = Eval.force_operand r.e.Session.core level in
          let level = unreflect r ctx level (Term.VDef (Term.level_type, [])) in
          typed (Term.Sort (Term.Universe level))
            (Term.VSort
               (Term.VUniverse
                  (Eval.level_successor e.core (Session.eval e ctx level))))
      | Term.VCon (id, [ number ]) when id = kit.sort_lit ->
          let number = Eval.force_operand r.e.Session.core number in
          let number = Values.natural r number in
          let rec level count =
            if count = 0 then Term.Def Term.level_zero
            else Term.App (Term.Def Term.level_suc, level (count - 1))
          in
          if number > 1_000_000 then
            raise (Term.Resource_exhausted Term.Literal);
          typed
            (Term.Sort (Term.Universe (level number)))
            (Term.VSort (Term.VUniverse (Term.VLevel (number + 1, []))))
      | _ -> Session.unsupported e r.token "unquoting this sort")
  | Term.VCon (id, [ literal ]) when id = kit.lit -> (
      let literal = Eval.force_operand r.e.Session.core literal in
      let literal_type builtin_name =
        Term.VDef (Values.need e r.token builtin_name, [])
      in
      match Values.view r literal with
      | Term.VCon (id, [ value ]) -> (
          let value = Eval.force_operand r.e.Session.core value in
          match Values.view r value with
          | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as literal)
            when id = kit.literal_nat ->
              typed (Term.Lit literal) (literal_type "NATURAL")
          | Term.VLit (Term.Text _ as literal) when id = kit.literal_string ->
              typed (Term.Lit literal) (literal_type "STRING")
          | Term.VLit (Term.Character _ as literal) when id = kit.literal_char
            ->
              typed (Term.Lit literal) (literal_type "CHAR")
          | Term.VLit (Term.Name _ as literal) when id = kit.literal_name ->
              typed (Term.Lit literal) (literal_type "QNAME")
          | Term.VLit (Term.Float _ as literal) when id = kit.literal_float ->
              typed (Term.Lit literal) (literal_type "FLOAT")
          (* Agda 2.8.0 fails internally on a reflected word literal. *)
          | _
            when not
                   (id = kit.literal_nat || id = kit.literal_float
                  || id = kit.literal_string || id = kit.literal_char
                  || id = kit.literal_name) ->
              Session.unsupported e r.token "unquoting this literal"
          | value -> Values.non_canonical r ~value "literal")
      | value -> Values.non_canonical r ~value "literal")
  | Term.VCon (id, [ meta; spine ]) when id = kit.meta -> (
      let meta = Eval.force_operand r.e.Session.core meta in
      let spine = Eval.force_operand r.e.Session.core spine in
      let hole =
        match (Values.view r meta, Values.items r spine) with
        | Term.VLit (Term.Metavariable meta), args -> (
            match Session.Generated.find_opt meta !(r.holes) with
            | Some saved
              when Reflection_holes.matches r ctx value meta args saved ->
                Some saved
            | Some saved -> Reflection_holes.generated r ctx value meta saved
            | _ -> None)
        | _ -> None
      in
      match hole with
      | Some (term, type_, _, _) -> typed term type_
      | _ ->
          Session.unsupported e r.token
            "unquoting a metavariable other than the hole of the tactic")
  | Term.VCon (id, []) when id = kit.unknown ->
      Metas.typed_meta e ctx r.token expected
  | Term.VCon (id, [ clauses; spine ]) when id = Lazy.force r.pattern_lambda ->
      let clauses = Eval.force_operand r.e.Session.core clauses in
      let spine = Eval.force_operand r.e.Session.core spine in
      pattern_lambda r ctx (Values.items r clauses) (Values.items r spine)
        expected
  | value -> Values.non_canonical r ~value "term"

(* Unapplied reflected lambdas use the same clause checks as written ones. *)
and pattern_lambda (r : Values.run) ctx clauses spine expected =
  let e = r.e in
  let absurd_clause = Values.need e r.token "AGDACLAUSEABSURD"
  and absurd_pattern = Values.need e r.token "AGDAPATABSURD" in
  match (List.map (Values.view r) clauses, spine) with
  | [ Term.VCon (clause, [ _; patterns ]) ], [] when clause = absurd_clause -> (
      let patterns = Eval.force_operand r.e.Session.core patterns in
      match List.map (Values.view r) (Values.items r patterns) with
      | [ Term.VCon (arg, [ info; pattern ]) ] when arg = r.kit.arg -> (
          let info = Eval.force_operand r.e.Session.core info in
          let pattern = Eval.force_operand r.e.Session.core pattern in
          match Values.view r pattern with
          | Term.VCon (id, [ _ ]) when id = absurd_pattern ->
              let absurd =
                { (Values.placeholder r.token) with form = Parse.Absurd }
              in
              let pattern =
                match Values.argument_info r info with
                | Term.Explicit -> absurd
                | Term.Implicit -> { absurd with form = Parse.Braces absurd }
                | Term.Instance ->
                    { absurd with form = Parse.Double_braces absurd }
              in
              settle_tactic_instances r;
              let clause : Parse.lam_clause =
                { patterns = [ pattern ]; body = None; local_where = None }
              in
              let form = Parse.Ext_lambda (None, [ clause ]) in
              Expression.check e ctx { absurd with form } expected
          | _ ->
              Session.unsupported e r.token
                "unquoting a pattern-matching lambda")
      | _ -> Session.unsupported e r.token "unquoting a pattern-matching lambda"
      )
  | Term.VCon (clause, [ _; patterns; _ ]) :: _, []
    when clause = Values.need e r.token "AGDACLAUSECLAUSE"
         && (match Eval.force e.core expected with
            | Term.VPi _ -> true
            | _ -> false)
         &&
         match Values.items r (Eval.force_operand e.core patterns) with
         | [] -> false
         | first :: _ ->
             Option.is_none
               (Values.projection r (Values.need e r.token "AGDAPATPROJ") first)
    ->
      (* Reconstruct ordinary clauses in the enclosing term's context.
         The compiler owns coverage, index refinement and dot checks.
         It must consume the generated callbacks before we leave scope. *)
      if !(r.catching) > 0 then
        Session.unsupported e r.token
          "a pattern lambda inside catchTC or runSpeculative";
      let saved = e.Session.generated in
      Fun.protect ~finally:(fun () -> e.generated <- saved) @@ fun () ->
      let generation = Lazy.force r.generation in
      let node value =
        match
          Reflected_clauses.clause_node ~outer:ctx ~unreflect r generation value
        with
        | ([], []), node when node.Session.patterns <> [] -> node
        | _ ->
            Session.unsupported e r.token "unquoting a pattern-matching lambda"
      in
      let nodes = List.map node clauses in
      e.auxiliaries <- e.auxiliaries + 1;
      let name = Printf.sprintf "λ-%d" e.auxiliaries in
      let id =
        Session.add_function e ctx name
          (Eval.quote_signature e.core ctx.level expected)
      in
      (* The enclosing declaration owns the tactic's hole. It is still
         open until [unify] receives the compiled function. *)
      Definitions.define_function ~defer_metas:true e ctx id r.token nodes;
      (match (Term.global e.core id).Term.definition with
      | Term.Function { Term.tree = Some _; _ } -> ()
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
        | Term.VCon (id, [ telescope; patterns; body ])
          when let telescope = Eval.force_operand r.e.Session.core telescope in
               id = clause && Values.items r telescope = [] ->
            let patterns = Eval.force_operand r.e.Session.core patterns in
            let body = Eval.force_operand r.e.Session.core body in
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
        Session.unsupported e r.token
          "a copattern lambda inside catchTC or runSpeculative";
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
  Session.erased_position r.e true (fun () -> type_in_context r ctx value)

and type_in_context (r : Values.run) ctx value =
  let e = r.e and kit = r.kit in
  match Values.view r value with
  | Term.VCon (id, [ domain; codomain ]) when id = kit.pi -> (
      let domain = Eval.force_operand r.e.Session.core domain in
      let codomain = Eval.force_operand r.e.Session.core codomain in
      match (Values.view r domain, Values.view r codomain) with
      | Term.VCon (_, [ info; domain ]), Term.VCon (_, [ text; codomain ]) ->
          let info = Eval.force_operand r.e.Session.core info in
          let domain = Eval.force_operand r.e.Session.core domain in
          let text = Eval.force_operand r.e.Session.core text in
          let codomain = Eval.force_operand r.e.Session.core codomain in
          let visibility, erased = Values.argument_mode r info in
          let binder =
            {
              (Term.explicit (Values.text_of r text)) with
              Term.visibility;
              erased;
            }
          in
          let domain, domain_sort = type_of r ctx domain in
          let inner =
            Session.bind e ctx binder.Term.name binder
              (Session.eval e ctx domain)
          in
          let codomain, codomain_sort = type_of r inner codomain in
          let sort =
            try
              (* As for a written Pi, let a level metavariable escape the
                 binder only by solving it to a level in the outer context.
                 A rigid dependency still forces an infinite sort. *)
              Metas.used_function_sort e ctx domain_sort codomain_sort
            with Term.Invalid_function_sort ->
              raise
                (Values.Failed
                   (Metas.function_sort_error e ctx domain_sort codomain_sort))
          in
          (Term.Pi (binder, domain, codomain), sort)
      | _ -> Values.non_canonical r "function type")
  | Term.VCon (id, _) when id = kit.def -> (
      (* A descriptor such as [Desc ℓ a b] lives in Setω. Check the
         application before choosing its sort, as for a written type. *)
      let expected = Session.eval e ctx (Session.fresh_meta e ctx) in
      let term = unreflect r ctx value expected in
      match Eval.force e.core expected with
      | Term.VSort sort -> (term, sort)
      | Term.VFlex _ ->
          let sort = Sizes.open_sort e (Metas.fresh_universe_level e ctx) in
          Session.unify e ctx r.token expected (Term.VSort sort);
          (term, sort)
      | Term.VBlocked _ ->
          Session.unsupported e r.token "a blocked reflected sort"
      | other ->
          raise (Values.Failed (Session.show e ctx other ^ " is not a sort")))
  | _ ->
      let level =
        Metas.typed_meta e ctx r.token (Term.VDef (Term.level_type, []))
      in
      let sort = Term.VUniverse (Session.eval e ctx level) in
      (unreflect r ctx value (Term.VSort sort), sort)

and argument (r : Values.run) value =
  match Values.view r value with
  | Term.VCon (id, [ info; item ]) when id = r.kit.arg ->
      let info = Eval.force_operand r.e.Session.core info in
      let item = Eval.force_operand r.e.Session.core item in
      {
        Operators.arg_visibility = fst (Values.argument_mode r info);
        arg_name = None;
        arg_tree = Mixfix.Leaf (stand_in r item);
        arg_binders = [];
        arg_checker = Some (fun ctx expected -> unreflect r ctx item expected);
      }
  | value -> Values.non_canonical r ~value "argument"

(* A sole absurd clause needs only its domain. Inspect the raw spine
   without forcing an operand while planning the application. *)
and stand_in (r : Values.run) item =
  let arg = Values.placeholder r.token in
  match Values.view r item with
  | Term.VCon (id, [ clauses; _ ]) when id = Lazy.force r.pattern_lambda -> (
      let delayed = { arg with form = Parse.Ext_lambda (None, []) } in
      match clauses.Term.operand_raw with
      | Term.VCon (c, [ t; h ]) when c = r.kit.cons -> (
          match (h.operand_raw, t.operand_raw) with
          | Term.VCon (a, _), Term.VCon (n, [])
            when n = r.kit.nil && a = Values.need r.e r.token "AGDACLAUSEABSURD"
            ->
              arg
          | _ -> delayed)
      | _ -> delayed)
  | _ -> arg

and apply ~infer (r : Values.run) ctx term type_ spine expected =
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
      else Values.prepare_path r ctx term type_ expected items
    in
    Heads.check_application ~check:Expression.check_argument
      ~apply:Expression.apply_arguments r.e ctx r.token term type_ arguments
      expected

(* A pattern lambda can contain another reflected term in its clause body. *)
and clause_node (r : Values.run) generation value =
  Reflected_clauses.clause_node ~outer:r.origin ~unreflect r generation value
