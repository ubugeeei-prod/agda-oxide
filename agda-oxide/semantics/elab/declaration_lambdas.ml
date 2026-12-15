let map_lambda_tree ~visit ~slot ~offset ~rename_clause =
  let rec rewrite inner tree =
    visit ();
    match tree with
    | Core.Unreachable -> Core.Unreachable
    | Core.Copattern _ as tree -> tree
    | Core.Body term -> Core.Body (rename_clause inner term)
    | Core.Bind rest -> Core.Bind (rewrite (inner + 1) rest)
    | Core.Bound (term, rest) ->
        Core.Bound (rename_clause inner term, rewrite (inner + 1) rest)
    | Core.Split { slot = split; data; branches; index_refinements } ->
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
        Core.Split { slot = slot split; data; branches; index_refinements }
    | Core.Split_literal { slot = split; cases; fallback } ->
        let cases =
          Iarray.map (fun (key, branch) -> (key, rewrite inner branch)) cases
        in
        Core.Split_literal
          { slot = slot split; cases; fallback = rewrite inner fallback }
  in
  rewrite

(* Strengthen a checked, private helper over the captures used by its tree
   and type. Each retained binder also retains the captures in its domain. *)
let lambda_reference e (ctx : Session.ctx) id =
  let original () = fst (Heads.global_reference e ctx id ctx.Context.level) in
  let capture_count = ctx.level in
  let work = min 4_096 (Core.remaining_steps e.Session.core / 4) in
  if
    capture_count = 0 || capture_count > work
    || Core.global_count e.core <> id + 1
  then original ()
  else
    let exception Keep in
    let work = ref work in
    let visit () =
      if !work = 0 then raise Keep;
      decr work;
      Core.tick e.core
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
      | Core.Var offset -> capture ~outer ~inner offset
      | Core.Meta _ -> raise Keep
      | Core.Def found when found = id -> raise Keep
      | Core.Def _ | Core.Con _ | Core.Lit _
      | Core.Sort
          ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
          | Core.Interval_universe | Core.Level_universe | Core.Size_universe )
        ->
          ()
      | Core.Lam (_, body) -> inspect ~outer (inner + 1) body
      | Core.Pi (_, domain, body) ->
          inspect ~outer inner domain;
          inspect ~outer (inner + 1) body
      | Core.App (head, argument) ->
          inspect ~outer inner head;
          inspect ~outer inner argument
      | Core.Proj (value, _, _)
      | Core.Sort
          (Core.Universe value | Core.Proposition value | Core.Strict value) ->
          inspect ~outer inner value
    in
    let inspect_clause = inspect ~outer:capture_count in
    let rec examine inner tree =
      visit ();
      match tree with
      | Core.Unreachable -> ()
      (* The functions of the fields take every capture. *)
      | Core.Copattern _ -> raise Keep
      | Core.Body term -> inspect_clause inner term
      | Core.Bind rest -> examine (inner + 1) rest
      | Core.Bound (term, rest) ->
          inspect_clause inner term;
          examine (inner + 1) rest
      | Core.Split { slot; branches; index_refinements; _ } ->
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
      | Core.Split_literal { slot; cases; fallback } ->
          mark slot;
          Iarray.iter (fun (_, branch) -> examine inner branch) cases;
          examine inner fallback
    in
    let rec telescope slot bindings type_ tree =
      if slot = capture_count then (bindings, type_, tree)
      else (
        visit ();
        match (type_, tree) with
        | Core.Pi (binder, domain, rest), Core.Bind body ->
            telescope (slot + 1) ((slot, binder, domain) :: bindings) rest body
        | _ -> raise Keep)
    in
    try
      let global = Core.global e.core id in
      let fn, tree =
        match global.Core.definition with
        | Core.Function
            ({
               Core.tree = Some tree;
               Core.constant = None;
               Core.builtin = None;
             } as fn) ->
            (fn, tree)
        | _ -> raise Keep
      in
      (* Metavariables solved since the helper was checked take every
         capture as an argument; their solutions show which are used. *)
      let zonk inner term =
        let env =
          List.init inner (fun index ->
              { Core.operand_raw = Core.VRigid (inner - 1 - index, []) })
        in
        Generalization.zonk e
          { ctx with Context.level = inner; Context.env }
          term
      in
      let rec zonk_tree inner = function
        | (Core.Unreachable | Core.Copattern _) as tree -> tree
        | Core.Body term -> Core.Body (zonk inner term)
        | Core.Bind rest -> Core.Bind (zonk_tree (inner + 1) rest)
        | Core.Bound (term, rest) ->
            Core.Bound (zonk inner term, zonk_tree (inner + 1) rest)
        | Core.Split ({ branches; _ } as split) ->
            Core.Split
              {
                split with
                branches =
                  Iarray.map
                    (Option.map (fun (fields, branch) ->
                         (fields, zonk_tree (inner + fields) branch)))
                    branches;
              }
        | Core.Split_literal { slot; cases; fallback } ->
            Core.Split_literal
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
        | Core.Var index -> Core.Var (offset ~outer ~kept ~inner index)
        | Core.Lam (binder, body) -> Core.Lam (binder, same (inner + 1) body)
        | Core.Pi (binder, domain, body) ->
            Core.Pi
              ( Core.map_binder_terms (same inner) binder,
                same inner domain,
                same (inner + 1) body )
        | Core.App (head, argument) ->
            Core.App (same inner head, same inner argument)
        | Core.Proj (value, field, projection) ->
            Core.Proj (same inner value, field, projection)
        | Core.Sort (Core.Universe level) ->
            Core.Sort (Core.Universe (same inner level))
        | Core.Sort (Core.Proposition level) ->
            Core.Sort (Core.Proposition (same inner level))
        | Core.Sort (Core.Strict level) ->
            Core.Sort (Core.Strict (same inner level))
        | ( Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
          | Core.Sort
              ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
              | Core.Interval_universe | Core.Level_universe
              | Core.Size_universe ) ) as term ->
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
              Core.Pi
                ( Core.map_binder_terms (rename ~outer:slot ~kept 0) binder,
                  rename ~outer:slot ~kept 0 domain,
                  body ))
          (rename_clause 0 type_) bindings
      in
      let tree = Definitions.wrap retained (rewrite 0 tree) in
      let type_value = Core.eval e.core [] closed in
      let reference = ref (Core.Def id) in
      for slot = 0 to capture_count - 1 do
        if live.(slot) >= 0 then
          reference := Core.App (!reference, Core.Var (capture_count - 1 - slot))
      done;
      global.type_ <- closed;
      global.type_value <- type_value;
      fn.Core.tree <- Some tree;
      !reference
    with Keep -> original ()

(* A clause lambda in a signature can mention generalizable variables
   in the branches even when its type mentions none. Insert their
   binders after the enclosing section and apply them at the use. *)
let signature_lambda e (ctx : Session.ctx) id (g : Session.generalization) =
  let global = Core.global e.Session.core id in
  match global.Core.definition with
  | Core.Function
      ({ Core.tree = Some tree; Core.constant = None; Core.builtin = None } as
       fn)
    when Core.global_count e.core = id + 1
         && ctx.Context.level >= g.Session.outer.level ->
      let rec strip n type_ tree =
        if n = 0 then (type_, tree)
        else
          match (type_, tree) with
          | Core.Pi (_, _, body), Core.Bind rest -> strip (n - 1) body rest
          | _ -> raise (Core.Internal "lambda context")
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
            ~visit:(fun () -> Core.tick e.core)
            ~slot ~offset ~rename_clause 0 tree
        in
        let type_value = Core.eval e.core [] closed in
        global.type_ <- closed;
        global.type_value <- type_value;
        fn.Core.tree <- Some (Definitions.wrap (ctx.level + count) tree);
        Session.signature_reference e ctx id prefix arguments
  | _ -> lambda_reference e ctx id

(* A pattern-matching lambda is an auxiliary function over the context.
   Its signature keeps the family calls of the expected type for lossy
   inference, as a split's signature does. *)
let extended_lambda e ctx (expr : Parse.expr) expected =
  e.Session.auxiliaries <- e.Session.auxiliaries + 1;
  let name = Printf.sprintf "λ-%d" e.auxiliaries in
  let id =
    Session.add_function e ctx name
      (Core.quote_signature e.core ctx.Context.level expected)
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
      Definitions.define_group ~allow_named:false e ctx id name expr.first mine;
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
        | _ -> raise (Core.Internal "not a pattern-matching lambda")
      in
      let before = Core.postponed e.core in
      (* A branch placeholder can get its type from a later dependent
         field. Check coverage now and leave its obligation to the enclosing
         definition, whose metavariable range includes this helper. *)
      let defer_metas =
        e.nesting > 0
        && List.exists
             (fun (clause : Session.node) ->
               match clause.body with
               | Some { Parse.form = Parse.Underscore; _ } -> true
               | _ -> false)
             nodes
      in
      Definitions.define_function ~defer_metas e ctx id expr.first nodes;
      (match e.quoted_patterns with
      | None -> ()
      | Some patterns ->
          Session.Ids.replace patterns id
            (List.map (fun (node : Session.node) -> node.patterns) nodes));
      (match expr.form with
      | Parse.Absurd_lambda _ ->
          (Core.global e.core id).Core.absurd_lambda <- true
      | _ -> ());
      match e.generalizing with
      | Some ({ Session.created = _ :: _; _ } as g) ->
          signature_lambda e ctx id g
      (* A path boundary can already have saved a call to the helper
         with every capture. Keep its arity until those equations run. *)
      | _ when Core.postponed e.core != before ->
          fst (Heads.global_reference e ctx id ctx.level)
      | _ -> lambda_reference e ctx id)
