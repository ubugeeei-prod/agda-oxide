let explicit_operand a =
  a.Operators.arg_visibility = Core.Explicit
  && a.arg_name = None && a.arg_checker = None && a.arg_binders = []

(* Only direct references to a closed signature. Leave notation,
   aliases, macros and local shadowing to ordinary elaboration. *)
let global_application_tree e ctx (tree : Parse.expr Mixfix.tree) =
  match tree with
  | Mixfix.Apply
      ( Mixfix.Leaf ({ form = Parse.Ident; first; last } as atom),
        (([ _; _ ] | [ _; _; _ ]) as args) )
    when first = last
         && Context.lookup ctx (Session.text e first) < 0
         && Option.is_none (Heads.macro_entity e ctx atom) -> (
      match Session.find_entity e atom with
      | Some (Session.Global { id; prefix = 0; _ }) ->
          let args = List.map (Operators.argument_of e) args in
          if List.for_all explicit_operand args then Some (atom, id, args)
          else None
      | _ -> None)
  | _ -> None

let global_application e ctx expr =
  global_application_tree e ctx (Operators.tree_of e ctx expr)

(* A parenthesized partial map can need its last argument to infer
   the two function domains. Only regroup a closed prefix application
   whose source and target use the same binary datatype. *)
let binary_map e data id =
  let rec head = function
    | Core.App (fn, _) ->
        Core.tick e.Session.core;
        head fn
    | Core.Def owner -> owner = data
    | _ -> false
  in
  let rec signature = function
    | Core.Pi ({ visibility = Core.Implicit; _ }, _, body) ->
        Core.tick e.core;
        signature body
    | Core.Pi
        ( { visibility = Core.Explicit; _ },
          Core.Pi _,
          Core.Pi
            ( { visibility = Core.Explicit; _ },
              Core.Pi _,
              Core.Pi
                ( { visibility = Core.Explicit; _ },
                  Core.App (Core.App (input, _), _),
                  Core.App (Core.App (output, _), _) ) ) ) ->
        head input && head output
    | _ -> false
  in
  signature (Core.global e.core id).Core.type_

(* A parenthesized map needs its source argument and an overloaded
   path constructor needs the expected datatype. Keep a resolved
   prefix together with its last argument, preserving each operand. *)
let grouped_application e ctx (tree : Parse.expr Mixfix.tree) expected =
  let rec constructor (expr : Parse.expr) =
    match expr.form with
    | Parse.Paren inner ->
        Core.tick e.Session.core;
        constructor inner
    | Parse.Raw_app (({ form = Parse.Ident; first; last } as head) :: _)
      when first = last && Context.lookup ctx (Session.text e first) < 0 -> (
        match Session.find_entity e head with
        | Some (Session.Constructors (_ :: _ :: _)) -> (
            match Operators.tree_of e ctx expr with
            | Mixfix.Apply (Mixfix.Leaf atom, _) as prefix when atom == head ->
                Some prefix
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  match (tree, expected) with
  | ( Mixfix.Apply
        ( Mixfix.Leaf { Parse.form = Parse.Paren inner; _ },
          ([ Mixfix.Leaf { form = (Parse.Ident | Parse.Paren _) as arg; _ } ] as
           args) ),
      Core.VDef (data, _) )
    when Option.is_some (Session.datatype_of e data) -> (
      let fallback () =
        if Options.cubical e.options = `None then tree
        else
          match constructor inner with
          | Some head -> Mixfix.Apply (head, args)
          | None -> tree
      in
      match (inner.form, arg) with
      | Parse.Raw_app [ _; _; _ ], Parse.Paren _ -> (
          let prefix = Operators.tree_of e ctx inner in
          match global_application_tree e ctx prefix with
          | Some (_, id, [ _; _ ]) when binary_map e data id ->
              Mixfix.Apply (prefix, args)
          | _ -> fallback ())
      | _ -> fallback ())
  | _ -> tree

(* An instance may compute the very first binder of a lambda. Inside
   another lambda its search can wait for the outer domain to settle,
   since that domain might expose instance fields. Keep the goal live
   until checking the enclosing result has constrained those fields. *)
let waits_for_instance e expected =
  e.Session.instance_obligations <> []
  &&
  match Core.force e.core expected with
  | Core.VBlocked (_, _, blocker) when blocker >= 0 ->
      Instances.try_blocker e blocker = `Waiting
  | _ -> false

(* A pending instance can compute a projection under a sum, as
   in [Choice (n ≡ zero) (n ≡ index i)]. Wait only on a projected
   instance or a computation blocked by it. A rigid application
   mentioning the instance is still rigid. *)
let waits_for_projected_index e spine =
  let projected operand =
    match Core.force e.Session.core (Core.force_operand e.core operand) with
    | Core.VFlex (meta, Core.EProj _ :: _)
    | Core.VBlocked (_, Core.EProj _ :: _, meta)
      when meta >= 0 ->
        List.exists
          (fun goal ->
            Core.tick e.core;
            Metas.instance_meta goal = meta)
          e.instance_obligations
    | _ -> false
  in
  let equality = function
    | Core.EApp operand -> (
        Core.tick e.core;
        match Core.force e.core (Core.force_operand e.core operand) with
        | Core.VDef (id, Core.EApp right :: Core.EApp left :: _)
          when Session.builtin e "EQUALITY" = Some id ->
            projected left || projected right
        | _ -> false)
    | _ -> false
  in
  List.exists equality spine

(* A view of the UI library that may wait or fail, where one that does
   neither is expected, needs a boundary. The type error says which. *)
let html_hint (diagnostic : Session.diagnostic) =
  let message = diagnostic.message in
  let mentions word =
    let size = String.length word in
    let rec from index =
      index + size <= String.length message
      && (String.sub message index size = word || from (index + 1))
    in
    from 0
  in
  (* An error row prints as [faults r n c]; [never] is the row of no error. *)
  let fails =
    (mentions "mayFail" && mentions "never")
    || mentions "(faults false false false)"
       && (mentions "(faults true"
          || mentions "(faults false true"
          || mentions "(faults false false true")
  in
  let hint =
    if not (mentions "!=<") then None
    else if mentions "mayWait" && mentions "ready" then
      Some
        "This expression depends on an asynchronous signal. Consider wrapping \
         it in <Suspense>."
    else if fails then
      Some "This expression may fail. Consider wrapping it in <ErrorBoundary>."
    else None
  in
  match hint with
  | Some hint when not (mentions hint) ->
      { diagnostic with message = message ^ ". " ^ hint }
  | _ -> diagnostic

(* An application one of whose operands is a lambda with clauses. *)
let rec clause_operand (expr : Parse.expr) =
  let rec clauses (expr : Parse.expr) =
    match expr.form with
    | Parse.Ext_lambda _ | Parse.Absurd_lambda _ -> true
    | Parse.Paren inner -> clauses inner
    | _ -> false
  in
  match expr.form with
  | Parse.Raw_app atoms -> List.exists clauses atoms
  | Parse.Paren inner -> clause_operand inner
  | _ -> false

(* A lambda with clauses cannot match on an argument whose type is still a
   metavariable. Agda postpones it until the type is known; here it waits
   with the ambiguous constructors, and is checked as it stands if nothing
   settles the type. A clause that only binds variables is checked now. *)
and waits_for_telescope ?(record_patterns = false) e ctx expected =
  let rec domain level type_ =
    match Core.force e.Session.core type_ with
    | Core.VFlex _ -> true
    | Core.VPi (binder, domain_type, closure) ->
        if binder.Core.visibility = Core.Explicit then
          (match Core.force e.core domain_type with
          | Core.VFlex _ -> true
          | Core.VDef (data, Core.EApp right :: Core.EApp left :: _)
            when record_patterns && Session.builtin e "EQUALITY" = Some data ->
              (* Matching [refl] in [{n} → ?x ≡ suc n] can depend on a
                 later use of the result. Give the use a chance
                 to determine the endpoint before splitting. *)
              let flexible operand =
                match Core.force e.core (Core.force_operand e.core operand) with
                | Core.VFlex _ -> true
                | _ -> false
              in
              flexible left || flexible right
          | Core.VDef (data, (_ :: _ as spine)) as value when record_patterns
            -> (
              (* A known record head can hide a field whose type is still
                 open. In [(_ , refl)] a later operand can supply the
                 family of the second projection before the nested split. *)
              match Session.datatype_of e data with
              | Some { Core.record = true; Core.defined = true; _ } ->
                  Session.term_has_meta e (Core.quote e.core level value)
              | _ ->
                  e.instance_postponing > 0
                  && e.instance_obligations <> []
                  && waits_for_projected_index e spine)
          | _ -> false)
          ||
          (* The result can depend on what the match learns, so it waits for
             the result as well. *)
          match
            Core.force e.core
              (Core.instantiate e.core closure (Core.VRigid (level, [])))
          with
          | Core.VFlex _ -> true
          | Core.VDef (id, Core.EApp right :: Core.EApp left :: _)
            when record_patterns && Session.builtin e "EQUALITY" = Some id ->
              (* In [(x : I) → f x ≡ ?g x], a later proof can determine
                 [g]. Splitting [x] first replaces the pattern variable
                 with a constructor in the unknown function's spine. *)
              let right = Core.force_operand e.Session.core right in
              let left = Core.force_operand e.Session.core left in
              let pointwise side =
                match Core.observed e.core (Core.force e.core side) with
                | Core.VFlex
                    ( _,
                      Core.EApp { Core.operand_raw = Core.VRigid (slot, []) }
                      :: _ ) ->
                    slot = level
                | _ -> false
              in
              pointwise right || pointwise left
          | _ -> false
        else
          domain (level + 1)
            (Core.instantiate e.core closure (Core.VRigid (level, [])))
    | _ -> false
  in
  domain ctx.Context.level expected

and waits_for_domain e ctx (clauses : Parse.lam_clause list) expected =
  let rec matches (pattern : Parse.expr) =
    match pattern.form with
    | Parse.Underscore | Parse.Braces _ | Parse.Double_braces _ -> false
    | Parse.Paren inner -> matches inner
    | Parse.Ident when pattern.first = pattern.last -> (
        match Session.find_entity e pattern with
        | Some (Session.Constructors _ | Session.Synonym _ | Session.Ambiguous _)
          ->
            true
        | _ -> false)
    | _ -> true
  in
  let rec first_match = function
    | [] -> false
    | Mixfix.Leaf { Parse.form = Braces _ | Double_braces _; _ } :: rest ->
        first_match rest
    | Mixfix.Leaf pattern :: _ -> matches pattern
    | _ :: _ -> true
  in
  (* An accumulator can precede the first split. An absurd pattern can
     follow one, as in [λ where z _ → refl; w ()]. Its index may still
     depend on a later operand. Inspect aligned explicit binders with
     fresh variables, without guessing constructor refinements. *)
  let is_absurd = function
    | Mixfix.Leaf { Parse.form = Parse.Absurd; _ } -> true
    | _ -> false
  in
  let rec later split level type_ = function
    | [] -> false
    | pattern :: rest -> (
        Core.tick e.core;
        match Core.force e.core type_ with
        | Core.VPi ({ visibility = Core.Explicit; _ }, domain, body) -> (
            let next split =
              rest <> []
              && later split (level + 1)
                   (Core.instantiate e.core body (Core.VRigid (level, [])))
                   rest
            in
            match pattern with
            | Mixfix.Leaf { Parse.form = Braces _ | Double_braces _; _ } ->
                false
            | Mixfix.Leaf { form = Absurd; _ } ->
                Session.term_has_meta e (Core.quote e.core level domain)
            | _ when split -> next true
            | Mixfix.Leaf
                ({ Parse.form = Parse.Ident | Parse.Underscore; _ } as atom)
              when not (matches atom) ->
                next false
            | _ ->
                (level > ctx.Context.level
                &&
                match Core.force e.core domain with
                | Core.VFlex _ -> true
                | _ -> false)
                || (List.exists is_absurd rest && next true))
        | _ -> false)
  in
  let clause_matches blocked (clause : Parse.lam_clause) =
    match clause.patterns with
    | [] -> false
    | [ pattern ] -> blocked && matches pattern
    (* The first atom of a mixfix constructor such as [ p ] can look
       like a variable. Use the same reading as the eventual split. *)
    | first :: _ as atoms ->
        (* A variable can precede a copattern. Its use determines whether
           the variable opens a path and which record the field projects. *)
        (blocked
        ||
        match first.form with
        | Parse.Ident | Parse.Underscore -> true
        | _ -> false)
        &&
        if Patterns.clause_projects e ctx clause then blocked
        else
          let args = Operators.resolve_pattern_arguments e ctx atoms in
          (blocked && first_match args) || later false ctx.level expected args
  in
  (* A written hidden constructor can split before the first visible
     domain. Later operands may determine the hidden carrier. Follow only
     aligned binders and leave implicit insertion to clause checking. *)
  let rec hidden level type_ (patterns : Parse.expr list) =
    match patterns with
    | ({ form = Braces _ | Double_braces _; _ } as atom) :: rest -> (
        Core.tick e.Session.core;
        let visibility, _, inner = Patterns.with_argument atom in
        match Core.force e.core type_ with
        | Core.VFlex _ -> matches inner
        | Core.VPi (binder, domain, body)
          when visibility = binder.Core.visibility ->
            (matches inner
            &&
            match Core.force e.core domain with
            | Core.VFlex _ -> true
            | _ -> false)
            || rest <> []
               && hidden (level + 1)
                    (Core.instantiate e.core body (Core.VRigid (level, [])))
                    rest
        | _ -> false)
    | _ -> false
  in
  List.exists
    (fun (c : Parse.lam_clause) -> hidden ctx.Context.level expected c.patterns)
    clauses
  || List.exists
       (clause_matches
          (waits_for_telescope ~record_patterns:true e ctx expected))
       clauses

and postpone_lambda e ctx (expr : Parse.expr) expected =
  Core.set_origin e.Session.core expr.first;
  let constructor_meta = Core.meta_count e.core in
  let term = Metas.typed_meta e ctx expr.first expected in
  e.constructor_obligations <-
    {
      Session.constructor_ctx = ctx;
      Session.constructor_meta;
      Session.constructor_placeholder = Session.eval e ctx term;
      Session.constructor_type = expected;
      Session.constructor_token = expr.first;
      Session.constructor_candidates = [];
      Session.constructor_operands =
        Session.Postponed_lambda
          {
            lambda = expr;
            lambda_scope = e.scope;
            lambda_fixities = e.fixities;
            lambda_notations = e.field_notations;
            lambda_erasing = e.erasing;
            lambda_compile_time = e.compile_time;
          };
    }
    :: e.constructor_obligations;
  term
