let map_lambda_tree ~visit ~slot ~offset ~rename_clause =
  let rec rewrite inner tree =
    visit ();
    match tree with
    | Term.Unreachable -> Term.Unreachable
    | Term.Copattern _ as tree -> tree
    | Term.Body term -> Term.Body (rename_clause inner term)
    | Term.Bind rest -> Term.Bind (rewrite (inner + 1) rest)
    | Term.Bound (term, rest) ->
        Term.Bound (rename_clause inner term, rewrite (inner + 1) rest)
    | Term.Split { slot = split; data; branches; index_refinements } ->
        let index_refinements =
          Option.map
            (fun facts ->
              Iarray.mapi
                (fun ordinal refinements ->
                  visit ();
                  match Iarray.get branches ordinal with
                  | None -> []
                  | Some (fields, _) ->
                      let inner = inner + fields in
                      List.map
                        (fun (index, term) ->
                          (offset ~inner index, rename_clause inner term))
                        refinements)
                facts)
            index_refinements
        in
        let branches =
          Iarray.map
            (fun branch ->
              visit ();
              Option.map
                (fun (fields, branch) ->
                  (fields, rewrite (inner + fields) branch))
                branch)
            branches
        in
        Term.Split { slot = slot split; data; branches; index_refinements }
    | Term.Split_literal { slot = split; cases; fallback } ->
        let cases =
          Iarray.map (fun (key, branch) -> (key, rewrite inner branch)) cases
        in
        Term.Split_literal
          { slot = slot split; cases; fallback = rewrite inner fallback }
  in
  rewrite

(* Strengthen a checked, private helper over the captures used by its tree
   and type. Each retained binder also retains the captures in its domain. *)
let lambda_reference e (ctx : Session.ctx) id =
  let original () = fst (Heads.global_reference e ctx id ctx.Context.level) in
  let capture_count = ctx.level in
  let work = min 4_096 (Term.remaining_steps e.Session.core / 4) in
  if
    capture_count = 0 || capture_count > work
    || Term.global_count e.core <> id + 1
  then original ()
  else
    let exception Keep in
    let work = ref work in
    let visit () =
      if !work = 0 then raise Keep;
      decr work;
      Term.tick e.core
    in
    let live = Array.make capture_count (-1) in
    let mark slot =
      if slot < 0 then raise Keep;
      if slot < capture_count then live.(slot) <- 0
    in
    let capture ~outer ~inner offset =
      if offset >= inner then mark (outer + inner - 1 - offset)
    in
    let rec inspect ~outer inner term =
      visit ();
      match term with
      | Term.Var offset -> capture ~outer ~inner offset
      | Term.Meta _ -> raise Keep
      (* Zonk can replace an inferred receiver with its eta constructor.
         Under a recursive copattern that exposes an unapplied auxiliary
         instead of the field call on its argument. Keep the original
         helper so termination can recover the instance search witness. *)
      | Term.Def found
        when found = id
             || List.exists
                  (fun owner ->
                    visit ();
                    match
                      Session.Ids.find_opt e.session.copattern_fields owner
                    with
                    | Some (_, fields) ->
                        Array.exists
                          (fun field ->
                            visit ();
                            field = found)
                          fields
                    | None -> false)
                  e.active_copatterns ->
          raise Keep
      | Term.Def _ | Term.Con _ | Term.Lit _
      | Term.Sort
          ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
          | Term.Interval_universe | Term.Level_universe | Term.Size_universe )
        ->
          ()
      | Term.Lam (_, body) -> inspect ~outer (inner + 1) body
      | Term.Pi (_, domain, body) ->
          inspect ~outer inner domain;
          inspect ~outer (inner + 1) body
      | Term.App (head, argument) ->
          inspect ~outer inner head;
          inspect ~outer inner argument
      | Term.Proj (value, _, _)
      | Term.Sort
          (Term.Universe value | Term.Proposition value | Term.Strict value) ->
          inspect ~outer inner value
    in
    let inspect_clause = inspect ~outer:capture_count in
    let rec examine inner tree =
      visit ();
      match tree with
      | Term.Unreachable -> ()
      (* The functions of the fields take every capture. *)
      | Term.Copattern _ -> raise Keep
      | Term.Body term -> inspect_clause inner term
      | Term.Bind rest -> examine (inner + 1) rest
      | Term.Bound (term, rest) ->
          inspect_clause inner term;
          examine (inner + 1) rest
      | Term.Split { slot; branches; index_refinements; _ } ->
          mark slot;
          Iarray.iteri
            (fun ordinal branch ->
              visit ();
              match branch with
              | None -> ()
              | Some (fields, branch) ->
                  let inner = inner + fields in
                  (match index_refinements with
                  | None -> ()
                  | Some facts ->
                      List.iter
                        (fun (offset, term) ->
                          capture ~outer:capture_count ~inner offset;
                          inspect_clause inner term)
                        (Iarray.get facts ordinal));
                  examine inner branch)
            branches
      | Term.Split_literal { slot; cases; fallback } ->
          mark slot;
          Iarray.iter (fun (_, branch) -> examine inner branch) cases;
          examine inner fallback
    in
    let rec telescope slot bindings type_ tree =
      if slot = capture_count then (bindings, type_, tree)
      else (
        visit ();
        match (type_, tree) with
        | Term.Pi (binder, domain, rest), Term.Bind body ->
            telescope (slot + 1) ((slot, binder, domain) :: bindings) rest body
        | _ -> raise Keep)
    in
    try
      let global = Term.global e.core id in
      let fn, tree =
        match global.Term.definition with
        | Term.Function
            ({
               Term.tree = Some tree;
               Term.constant = None;
               Term.builtin = None;
             } as fn) ->
            (fn, tree)
        | _ -> raise Keep
      in
      (* Metavariables solved since the helper was checked take every
         capture as an argument; their solutions show which are used. *)
      let zonk inner term =
        let env =
          List.init inner (fun index ->
              { Term.operand_raw = Term.VRigid (inner - 1 - index, []) })
        in
        Generalization.zonk e
          { ctx with Context.level = inner; Context.env }
          term
      in
      let rec zonk_tree inner = function
        | (Term.Unreachable | Term.Copattern _) as tree -> tree
        | Term.Body term -> Term.Body (zonk inner term)
        | Term.Bind rest -> Term.Bind (zonk_tree (inner + 1) rest)
        | Term.Bound (term, rest) ->
            Term.Bound (zonk inner term, zonk_tree (inner + 1) rest)
        | Term.Split ({ branches; _ } as split) ->
            Term.Split
              {
                split with
                branches =
                  Iarray.map
                    (Option.map (fun (fields, branch) ->
                         (fields, zonk_tree (inner + fields) branch)))
                    branches;
              }
        | Term.Split_literal { slot; cases; fallback } ->
            Term.Split_literal
              {
                slot;
                cases =
                  Iarray.map
                    (fun (key, branch) -> (key, zonk_tree inner branch))
                    cases;
                fallback = zonk_tree inner fallback;
              }
      in
      let tree = zonk_tree 0 tree in
      let bindings, type_, tree = telescope 0 [] (zonk 0 global.type_) tree in
      inspect_clause 0 type_;
      examine 0 tree;
      List.iter
        (fun (slot, _, domain) ->
          if live.(slot) >= 0 then inspect ~outer:slot 0 domain)
        bindings;
      let retained = ref 0 in
      for slot = 0 to capture_count - 1 do
        if live.(slot) >= 0 then (
          live.(slot) <- !retained;
          incr retained)
      done;
      if !retained = capture_count then raise Keep;
      let retained = !retained in
      let capture_slot slot =
        let position = live.(slot) in
        if position < 0 then raise Keep;
        position
      in
      let slot position =
        if position < capture_count then capture_slot position
        else retained + (position - capture_count)
      in
      let offset ~outer ~kept ~inner index =
        if index < inner then index
        else inner + kept - 1 - capture_slot (outer + inner - 1 - index)
      in
      let rec rename ~outer ~kept inner term =
        visit ();
        let same = rename ~outer ~kept in
        match term with
        | Term.Var index -> Term.Var (offset ~outer ~kept ~inner index)
        | Term.Lam (binder, body) -> Term.Lam (binder, same (inner + 1) body)
        | Term.Pi (binder, domain, body) ->
            Term.Pi
              ( Term.map_binder_terms (same inner) binder,
                same inner domain,
                same (inner + 1) body )
        | Term.App (head, argument) ->
            Term.App (same inner head, same inner argument)
        | Term.Proj (value, field, projection) ->
            Term.Proj (same inner value, field, projection)
        | Term.Sort (Term.Universe level) ->
            Term.Sort (Term.Universe (same inner level))
        | Term.Sort (Term.Proposition level) ->
            Term.Sort (Term.Proposition (same inner level))
        | Term.Sort (Term.Strict level) ->
            Term.Sort (Term.Strict (same inner level))
        | ( Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
          | Term.Sort
              ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
              | Term.Interval_universe | Term.Level_universe
              | Term.Size_universe ) ) as term ->
            term
      in
      let rename_clause = rename ~outer:capture_count ~kept:retained in
      let rewrite =
        map_lambda_tree ~visit ~slot
          ~offset:(offset ~outer:capture_count ~kept:retained)
          ~rename_clause
      in
      let closed =
        List.fold_left
          (fun body (slot, binder, domain) ->
            let kept = live.(slot) in
            if kept < 0 then body
            else
              Term.Pi
                ( Term.map_binder_terms (rename ~outer:slot ~kept 0) binder,
                  rename ~outer:slot ~kept 0 domain,
                  body ))
          (rename_clause 0 type_) bindings
      in
      let tree = Definitions.wrap retained (rewrite 0 tree) in
      let type_value = Eval.eval e.core [] closed in
      let reference = ref (Term.Def id) in
      for slot = 0 to capture_count - 1 do
        if live.(slot) >= 0 then
          reference := Term.App (!reference, Term.Var (capture_count - 1 - slot))
      done;
      global.type_ <- closed;
      global.type_value <- type_value;
      fn.Term.tree <- Some tree;
      !reference
    with Keep -> original ()

(* A clause lambda in a signature can mention generalizable variables
   in the branches even when its type mentions none. Insert their
   binders after the enclosing section and apply them at the use. *)
let signature_lambda e (ctx : Session.ctx) id (g : Session.generalization) =
  let global = Term.global e.Session.core id in
  match global.Term.definition with
  | Term.Function
      ({ Term.tree = Some tree; Term.constant = None; Term.builtin = None } as
       fn)
    when Term.global_count e.core = id + 1
         && ctx.Context.level >= g.Session.outer.level ->
      let rec strip n type_ tree =
        if n = 0 then (type_, tree)
        else
          match (type_, tree) with
          | Term.Pi (_, _, body), Term.Bind rest -> strip (n - 1) body rest
          | _ -> raise (Term.Internal "lambda context")
      in
      let type_, tree = strip ctx.level global.type_ tree in
      let rename_clause, close_type, arguments =
        Generalization.signature_scope e ctx g
      in
      let count = List.length arguments in
      if count = 0 then lambda_reference e ctx id
      else
        let prefix = g.outer.level in
        let slot i = if i < prefix then i else i + count in
        let offset ~inner i =
          if i < ctx.level - prefix + inner then i else i + count
        in
        let closed = close_type type_ in
        let tree =
          map_lambda_tree
            ~visit:(fun () -> Term.tick e.core)
            ~slot ~offset ~rename_clause 0 tree
        in
        let type_value = Eval.eval e.core [] closed in
        global.type_ <- closed;
        global.type_value <- type_value;
        fn.Term.tree <- Some (Definitions.wrap (ctx.level + count) tree);
        Session.signature_reference e ctx id prefix arguments
  | _ -> lambda_reference e ctx id

(* In [apply (step x) (case y of λ where …)], the application result
   can select [step]. Its input type is the result type of the branches.
   Let the enclosing declaration check those choices once the case
   function is available for conversion. *)
let feeds_constructor (e : Session.state) (ctx : Session.ctx) expected =
  let consumes meta (choice : Session.constructor_obligation) =
    Term.tick e.core;
    match choice.constructor_candidates with
    | _ :: _ :: _ -> (
        match Eval.force e.core choice.constructor_type with
        | Term.VPi (_, input, _) -> (
            match Eval.force e.core input with
            | Term.VFlex (other, _) -> meta = other
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  e.constructor_obligations <> []
  &&
  match Eval.force e.core expected with
  | Term.VPi (_, _, body) -> (
      let result = Eval.instantiate e.core body (Term.VRigid (ctx.level, [])) in
      match Eval.force e.core result with
      | Term.VFlex (meta, _) ->
          List.exists (consumes meta) e.constructor_obligations
      | _ -> false)
  | _ -> false

(* A private pattern lambda can capture a record rebuilt by an enclosing
   split as well as its individual fields. Preserve the shape only when
   the complete telescope is passed unchanged. As for local definitions,
   the reconstructed slot contributes no row or column of its own. *)
let remember_records (e : Session.state) (ctx : Session.ctx) id reference =
  let rec complete count = function
    | Term.App (fn, Term.Var index) when index = count ->
        Term.tick e.core;
        complete (count + 1) fn
    | Term.Def head -> head = id && count = ctx.level
    | _ -> false
  in
  let earlier slot field =
    Term.tick e.core;
    match field.Term.operand_raw with
    | Term.VRigid (level, ([] | [ Term.EProj _ ])) -> level >= 0 && level < slot
    | _ -> false
  in
  let captured slot = function
    | Term.VCon (constructor, fields) ->
        let data = (Term.constructor_info e.core constructor).Term.datatype in
        Session.Ids.mem e.session.inductive_records data
        && (not (Term.eta_record e.core data))
        && List.for_all (earlier slot) fields
    | _ -> false
  in
  if
    e.nesting > 0 && e.where_prefix = 0 && List.exists not ctx.bound
    && complete 0 reference
  then (
    let captures =
      lazy
        (Term.charge e.core ctx.level;
         Array.make ctx.level None)
    in
    let slot = ref ctx.level in
    List.iter2
      (fun accessible cell ->
        Term.tick e.core;
        decr slot;
        if (not accessible) && captured !slot cell.Term.operand_raw then
          (Lazy.force captures).(!slot) <- Some cell.operand_raw)
      ctx.bound ctx.env;
    if Lazy.is_val captures then
      e.termination_captures <-
        (id, Iarray.of_array (Lazy.force captures)) :: e.termination_captures);
  reference

(* A pattern-matching lambda is an auxiliary function over the context.
   Its signature keeps the family calls of the expected type for lossy
   inference, as a split's signature does. *)
let extended_lambda e ctx (expr : Parse.expr) expected =
  e.Session.auxiliaries <- e.Session.auxiliaries + 1;
  let name = Printf.sprintf "λ-%d" e.auxiliaries in
  let id =
    Session.add_function e ctx name
      (Eval.quote_signature e.core ctx.Context.level expected)
  in
  match expr.form with
  | Parse.Ext_lambda (_, clauses)
    when List.exists (Patterns.clause_projects e ctx) clauses ->
      (* Clauses that project the result define a record value by
         copatterns, as the clauses of a function do. *)
      let mine =
        List.map
          (fun (clause : Parse.lam_clause) ->
            let token =
              match clause.patterns with
              | atom :: _ -> atom.first
              | [] -> expr.first
            in
            let lhs =
              Patterns.applied e ctx
                (Patterns.Lhs_name (name, expr.first, []))
                (Operators.resolve_pattern_arguments e ctx clause.patterns)
            in
            ( token,
              {
                Parse.lhs = expr;
                catchall = None;
                with_patterns = [];
                rewrites = [];
                using_ = [];
                withs = [];
                rhs = clause.body;
                where_ =
                  Option.map (fun ds -> Parse.Local_where ds) clause.local_where;
              },
              lhs ))
          clauses
      in
      (* A size bound on a copattern can still depend on the enclosing
         application's result. Its declaration owns the helper's metas. *)
      let defer_metas =
        !(e.size_constraints) <> []
        &&
        match Eval.force e.core expected with
        | Term.VDef (_, spine) ->
            List.exists
              (function
                | Term.EApp arg -> (
                    Term.tick e.core;
                    match Eval.force e.core (Eval.force_operand e.core arg) with
                    | Term.VFlex (meta, _) -> Sizes.constrained e meta
                    | _ -> false)
                | Term.EProj _ -> false)
              spine
        | _ -> false
      in
      Definitions.define_group ~allow_named:false ~defer_metas e ctx id name
        expr.first mine;
      fst (Session.global_reference e ctx id ctx.Context.level)
  | _ -> (
      let node patterns body =
        {
          Session.token = expr.first;
          Session.catchall = Session.Unmarked;
          Session.patterns;
          Session.with_patterns = [];
          Session.rewrites = [];
          Session.using_ = [];
          Session.withs = [];
          Session.body;
          Session.where_ = None;
          Session.children = [];
          Session.used = false;
        }
      in
      let nodes =
        match expr.form with
        | Parse.Absurd_lambda visibility ->
            [
              node
                [
                  {
                    Session.visibility = Operators.visibility_of visibility;
                    Session.argument = None;
                    Session.pattern = Session.P_absurd expr.first;
                    Session.origin = expr.first;
                  };
                ]
                None;
            ]
        | Parse.Ext_lambda (_, clauses) ->
            List.map
              (fun (clause : Parse.lam_clause) ->
                if Option.is_some clause.local_where then
                  Session.unsupported e expr.first
                    "a local block outside a copattern lambda";
                node
                  (List.map
                     (Patterns.argument_pattern e ctx)
                     (Operators.resolve_pattern_arguments e ctx clause.patterns))
                  clause.body)
              clauses
        | _ -> raise (Term.Internal "not a pattern-matching lambda")
      in
      let before = Term.postponed e.core in
      (* A branch placeholder can get its type from a later dependent
         field. Check coverage now and leave its obligation to the enclosing
         definition, whose metavariable range includes this helper. *)
      let rec awaits_result ~signature level type_ =
        Term.tick e.core;
        match Eval.force e.core type_ with
        | Term.VPi (_, _, body) ->
            awaits_result ~signature (level + 1)
              (Eval.instantiate e.core body (Term.VRigid (level, [])))
        | Term.VFlex _ -> not signature
        (* Comparing a type family with the other endpoint of an
           equality can determine levels in its branches. The helper
           has to be available before conversion can open them. *)
        | Term.VSort (Term.VUniverse _) -> true
        (* A record law can be replayed before the operation it mentions.
           The enclosing definition retries the equations after installing
           the operation and still checks every remaining hole. *)
        | result -> (not signature) && Metas.solution_has_meta e level result
      in
      let defer_metas =
        (* With a known domain the family is checked in the signature
           itself. Its levels are still in the signature's pending range. *)
        (match e.generalizing with
        | Some { created = []; _ } when Option.is_none e.quoted_patterns ->
            awaits_result ~signature:true ctx.level expected
        | _ -> false)
        || e.nesting > 0
           && ((before <> [] && feeds_constructor e ctx expected)
              (* A later operand or the expected result can still select
              a branch's instance. Its obligations remain due in the
              enclosing declaration. *)
              || Option.is_none e.generalizing
                 && awaits_result ~signature:false ctx.level expected
              || List.exists
                   (fun (clause : Session.node) ->
                     match clause.body with
                     | Some { Parse.form = Parse.Underscore; _ } -> true
                     | _ -> false)
                   nodes)
      in
      Definitions.define_function ~defer_metas e ctx id expr.first nodes;
      (* The private helper belongs to the enclosing nonterminating
         function. Withhold its checked tree before returning a reference,
         leaving uncompiled and unrelated group members alone. *)
      (if
         e.non_terminating_body && e.nesting > 0 && (not e.shadowing)
         && e.sealing = Session.Transparent
         && Option.is_none e.generalizing
         && Option.is_none e.quoted_patterns
       then
         match (Term.global e.core id).definition with
         | Term.Function { tree = Some _; builtin = None; constant = None } ->
             Session.withhold e id
               {
                 Session.owner = Session.Non_terminating;
                 withheld = None;
                 eta = false;
               }
         | _ -> ());
      (match e.quoted_patterns with
      | None -> ()
      | Some patterns ->
          Session.Ids.replace patterns id
            (List.map (fun (node : Session.node) -> node.patterns) nodes));
      (match expr.form with
      | Parse.Absurd_lambda _ ->
          (Term.global e.core id).Term.absurd_lambda <- true
      | _ -> ());
      match e.generalizing with
      | Some ({ Session.created = _ :: _; _ } as g) ->
          signature_lambda e ctx id g
      (* A path boundary can already have saved a call to the helper
         with every capture. Keep its arity until those equations run. *)
      | _ when Term.postponed e.core != before ->
          remember_records e ctx id
            (fst (Heads.global_reference e ctx id ctx.level))
      | _ -> remember_records e ctx id (lambda_reference e ctx id))
