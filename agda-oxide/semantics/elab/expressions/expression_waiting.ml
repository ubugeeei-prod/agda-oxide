(* In [subst (_∈ I) proof p] the type of the proof can depend on
   checking membership first. Let the ordinary section checker infer
   its domain when the expected codomain is already a sort. *)
let predicate_section (e : Session.state) (ctx : Context.t) side expected =
  match (side, expected) with
  | Mixfix.Before, Term.VPi (_, _, body) -> (
      let result = Eval.instantiate e.core body (Term.VRigid (ctx.level, [])) in
      match Eval.force e.core result with Term.VSort _ -> true | _ -> false)
  | _ -> false

(* A path result can determine the family F in a proof on two
   elements of F i1. Instance lookup in its body must see the fields
   of the actual domain. *)
let waits_for_endpoint (e : Session.state) ctx (expr : Parse.expr) expected =
  match expr.form with
  | Parse.Lambda
      ( [
          {
            visibility = Explicit;
            type_ = None;
            pattern = None;
            names = [ _ ];
            _;
          };
          {
            visibility = Explicit;
            type_ = None;
            pattern = None;
            names = [ _ ];
            _;
          };
        ],
        { form = Parse.Raw_app _; _ } ) -> (
      match expected with
      | Term.VPi ({ visibility = Term.Explicit; _ }, domain, body) -> (
          match Eval.force e.core domain with
          | Term.VDef (id, []) when Session.builtin e "INTERVAL" = Some id -> (
              (* In [apP (λ i e → e $ x) p], p can supply the family
                 at i before the action on e needs its instance. *)
              let point = Term.VRigid (ctx.Context.level, []) in
              match Eval.force e.core (Eval.instantiate e.core body point) with
              | Term.VPi ({ visibility = Term.Explicit; _ }, input, _) -> (
                  match Eval.force e.core input with
                  | Term.VFlex (_, Term.EApp arg :: _) -> (
                      match
                        Eval.force e.core (Eval.force_operand e.core arg)
                      with
                      | Term.VRigid (i, []) -> i = ctx.level
                      | _ -> false)
                  | _ -> false)
              | _ -> false)
          | Term.VFlex (_, Term.EApp arg :: _) -> (
              match
                Eval.interval_view e.core (Eval.force_operand e.core arg)
              with
              | Eval.Interval_endpoint _ -> true
              | _ -> false)
          | _ -> false)
      | _ -> false)
  | _ -> false

let explicit_operand a =
  a.Operators.arg_visibility = Term.Explicit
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
    | Term.App (fn, _) ->
        Term.tick e.Session.core;
        head fn
    | Term.Def owner -> owner = data
    | _ -> false
  in
  let rec signature = function
    | Term.Pi ({ visibility = Term.Implicit; _ }, _, body) ->
        Term.tick e.core;
        signature body
    | Term.Pi
        ( { visibility = Term.Explicit; _ },
          Term.Pi _,
          Term.Pi
            ( { visibility = Term.Explicit; _ },
              Term.Pi _,
              Term.Pi
                ( { visibility = Term.Explicit; _ },
                  Term.App (Term.App (input, _), _),
                  Term.App (Term.App (output, _), _) ) ) ) ->
        head input && head output
    | _ -> false
  in
  signature (Term.global e.core id).Term.type_

(* A parenthesized map needs its source argument and an overloaded
   path constructor needs the expected datatype. Keep a resolved
   prefix together with its last argument, preserving each operand. *)
let grouped_application e ctx (tree : Parse.expr Mixfix.tree) expected =
  let rec constructor (expr : Parse.expr) =
    match expr.form with
    | Parse.Paren inner ->
        Term.tick e.Session.core;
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
  (* In [(rec prop λ (x , p) → … p i …) (source)] the source fixes
     the type of the pair, including whether p is a path. Keep all
     three explicit operands in the same application plan. *)
  let rec eliminator core = function
    | Term.Pi ({ visibility = Term.Implicit; _ }, _, rest) ->
        Term.tick core;
        eliminator core rest
    | Term.Pi
        ( { visibility = Term.Explicit; _ },
          _,
          Term.Pi
            ( { visibility = Term.Explicit; _ },
              Term.Pi _,
              Term.Pi ({ visibility = Term.Explicit; _ }, _, _) ) ) ->
        true
    | _ -> false
  in
  let pattern_operand (inner : Parse.expr) =
    match inner.form with
    | Parse.Raw_app
        [ _; _; { form = Parse.Lambda ({ pattern = Some _; _ } :: _, _); _ } ]
      ->
        true
    | _ -> false
  in
  match (tree, expected) with
  | ( Mixfix.Apply
        ( Mixfix.Leaf { Parse.form = Parse.Paren inner; _ },
          ([ Mixfix.Leaf { form = Parse.Ident | Parse.Paren _; _ } ] as args) ),
      _ )
    when Options.cubical e.options <> `None && pattern_operand inner -> (
      let prefix = Operators.tree_of e ctx inner in
      match global_application_tree e ctx prefix with
      | Some (_, id, [ _; _ ])
        when eliminator e.core (Term.global e.core id).type_ ->
          Mixfix.Apply (prefix, args)
      | _ -> tree)
  | ( Mixfix.Apply
        ( Mixfix.Leaf { Parse.form = Parse.Paren inner; _ },
          ([ Mixfix.Leaf { form = (Parse.Ident | Parse.Paren _) as arg; _ } ] as
           args) ),
      Term.VDef (data, _) )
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

(* A typed lambda must be a function. When its type is an instance
   index, let its body constrain the codomain before a recursive
   function instance can specialize the still unknown index. *)
let indexes_instance (e : Session.state) meta =
  List.exists
    (fun (goal : Session.instance_obligation) ->
      Term.tick e.core;
      match Eval.force e.core goal.instance_goal with
      | Term.VDef (_, args) ->
          List.exists
            (function
              | Term.EApp arg -> (
                  Term.tick e.core;
                  match Eval.force e.core (Eval.force_operand e.core arg) with
                  | Term.VFlex (id, _) -> meta = id
                  | _ -> false)
              | Term.EProj _ -> false)
            args
      | _ -> false)
    e.instance_obligations

(* Two anonymous binders can be endpoints of a relation whose
   domain a later operand supplies. *)
let waits_for_wildcards (e : Session.state) bindings expected =
  let anonymous (binder : Parse.binding) =
    match binder with
    | { visibility = Explicit; names = [ x ]; type_ = None; pattern = None; _ }
      ->
        Lex.kind e.tokens x = Underscore
    | _ -> false
  in
  match bindings with
  | a :: b :: _ when anonymous a && anonymous b -> (
      match Eval.force e.core expected with Term.VFlex _ -> true | _ -> false)
  | _ -> false

(* An instance may compute the very first binder of a lambda. Inside
   another lambda its search can wait for the outer domain to settle,
   since that domain might expose instance fields. Keep the goal live
   until checking the enclosing result has constrained those fields. *)
let waits_for_instance e expected =
  e.Session.instance_obligations <> []
  &&
  match Eval.force e.core expected with
  | Term.VBlocked (_, _, blocker) when blocker >= 0 ->
      Instances.try_blocker e blocker = `Waiting
  | _ -> false

(* A later equality can fix the domain of a motive or a decoder index. *)
let waits_for_record_domain (e : Session.state) ctx pattern expected =
  match Eval.force e.core expected with
  | Term.VPi ({ Term.visibility = Term.Explicit; _ }, domain, body) -> (
      match (Eval.force e.core domain, body.body) with
      | Term.VFlex _, Term.Sort _ ->
          not (Binders.infers_record_domain e ctx pattern)
      | Term.VBlocked (_, _, blocker), _ -> blocker >= 0
      | _ -> false)
  | _ -> false

(* Wait for a projected instance or a computation blocked by it, as
   in [Choice (n ≡ zero) (n ≡ index i)]. A rigid application mentioning
   the instance is still rigid. *)
let waits_for_projected_index e spine =
  let projected operand =
    match Eval.force e.Session.core (Eval.force_operand e.core operand) with
    | Term.VFlex (meta, Term.EProj _ :: _)
    | Term.VBlocked (_, Term.EProj _ :: _, meta)
      when meta >= 0 ->
        List.exists
          (fun goal ->
            Term.tick e.core;
            Metas.instance_meta goal = meta)
          e.instance_obligations
    | _ -> false
  in
  let equality = function
    | Term.EApp operand -> (
        Term.tick e.core;
        match Eval.force e.core (Eval.force_operand e.core operand) with
        | Term.VDef (id, Term.EApp right :: Term.EApp left :: _)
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
and waits_for_telescope ?(record_patterns = false) (e : Session.state) ctx
    expected =
  let rec domain level type_ =
    match Eval.force e.core type_ with
    | Term.VFlex _ -> true
    | Term.VPi (binder, domain_type, closure) ->
        if binder.Term.visibility = Term.Explicit then
          (match Eval.force e.core domain_type with
          | Term.VFlex _ -> true
          (* The result of [mk] can fix [c] in a pattern on [El c].
             Replay only when a metavariable blocks the computation. *)
          | Term.VBlocked (_, _, blocker) -> record_patterns && blocker >= 0
          | Term.VDef (data, Term.EApp right :: Term.EApp left :: _)
            when record_patterns && Session.builtin e "EQUALITY" = Some data ->
              (* Matching [refl] in [{n} → ?x ≡ suc n] can depend on a
                 later use of the result. Give the use a chance
                 to determine the endpoint before splitting. *)
              let flexible operand =
                match Eval.force e.core (Eval.force_operand e.core operand) with
                | Term.VFlex _ -> true
                | _ -> false
              in
              flexible left || flexible right
          | Term.VDef (data, (_ :: _ as spine)) as value when record_patterns
            -> (
              (* A known record head can hide a field whose type is still
                 open. In [(_ , refl)] a later operand can supply the
                 family of the second projection before the nested split. *)
              match Session.datatype_of e data with
              | Some { Term.record = true; defined = true; _ } ->
                  Session.term_has_meta e (Eval.quote e.core level value)
              | Some { defined = true; indices; _ }
                when flexible_index e indices spine ->
                  true
              | _ ->
                  e.instance_postponing > 0
                  && e.instance_obligations <> []
                  && waits_for_projected_index e spine)
          | _ -> false)
          ||
          (* The result can depend on what the match learns, so it waits for
             the result as well. *)
          match
            Eval.force e.core
              (Eval.instantiate e.core closure (Term.VRigid (level, [])))
          with
          | Term.VFlex _ -> true
          | Term.VDef (id, Term.EApp right :: Term.EApp left :: _)
            when record_patterns && Session.builtin e "EQUALITY" = Some id ->
              (* In [(x : I) → f x ≡ ?g x], a later proof can determine
                 [g]. Splitting [x] first replaces the pattern variable
                 with a constructor in the unknown function's spine. *)
              let right = Eval.force_operand e.core right in
              let left = Eval.force_operand e.core left in
              let pointwise side =
                match Eval.observed e.core (Eval.force e.core side) with
                | Term.VFlex
                    ( _,
                      Term.EApp { Term.operand_raw = Term.VRigid (slot, []) }
                      :: _ ) ->
                    slot = level
                | _ -> false
              in
              pointwise right || pointwise left
          | _ -> false
        else
          domain (level + 1)
            (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | _ -> false
  in
  domain ctx.Context.level expected

(* In [(use (λ { here → … })) xs], xs can supply the missing list
   index of membership. The reversed spine ends with the parameters,
   which do not determine whether a constructor applies. *)
and flexible_index (e : Session.state) n = function
  | Term.EApp arg :: rest when n > 0 -> (
      Term.tick e.core;
      match Eval.force e.core (Eval.force_operand e.core arg) with
      | Term.VFlex _ -> true
      | Term.VCon (_, fields) when Options.erasure e.options ->
          (* A known cons can still hide an open element. A split can
             force a runtime binder to that meta applied to erased
             locals. Give the surrounding application a chance to
             determine the immediate fields before checking erasure. *)
          Eval.exists_value e.core
            (fun field ->
              match Eval.force e.core field with
              | Term.VFlex _ -> true
              | _ -> false)
            fields
          || flexible_index e (n - 1) rest
      | _ -> flexible_index e (n - 1) rest)
  | _ -> false

and waits_for_domain e (ctx : Context.t) (clauses : Parse.lam_clause list)
    expected =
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
        Term.tick e.core;
        match Eval.force e.core type_ with
        | Term.VPi ({ visibility = Term.Explicit; _ }, domain, body) -> (
            let next split =
              rest <> []
              && later split (level + 1)
                   (Eval.instantiate e.core body (Term.VRigid (level, [])))
                   rest
            in
            match pattern with
            | Mixfix.Leaf { Parse.form = Braces _ | Double_braces _; _ } ->
                false
            | Mixfix.Leaf { form = Absurd; _ } ->
                Session.term_has_meta e (Eval.quote e.core level domain)
            | _ when split -> next true
            | Mixfix.Leaf
                ({ Parse.form = Parse.Ident | Parse.Underscore; _ } as atom)
              when not (matches atom) ->
                next false
            | _ ->
                (level > ctx.level
                &&
                match Eval.force e.core domain with
                | Term.VFlex _ -> true
                | Term.VBlocked (_, _, blocker) -> blocker >= 0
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
        Term.tick e.Session.core;
        let visibility, _, inner = Patterns.with_argument atom in
        match Eval.force e.core type_ with
        | Term.VFlex _ -> matches inner
        | Term.VPi (binder, domain, body)
          when visibility = binder.Term.visibility ->
            (matches inner
            &&
            match Eval.force e.core domain with
            | Term.VFlex _ -> true
            | _ -> false)
            || rest <> []
               && hidden (level + 1)
                    (Eval.instantiate e.core body (Term.VRigid (level, [])))
                    rest
        | _ -> false)
    | _ -> false
  in
  (* Even a variable-only pattern lambda needs a telescope before its
     clauses can be checked. A use can supply the entire function type. *)
  (match Eval.force e.core expected with Term.VFlex _ -> true | _ -> false)
  || List.exists
       (fun (c : Parse.lam_clause) -> hidden ctx.level expected c.patterns)
       clauses
  || List.exists
       (clause_matches
          (waits_for_telescope ~record_patterns:true e ctx expected))
       clauses

and postpone_lambda ?placeholder ?operand ?tree e ctx (expr : Parse.expr)
    expected =
  Term.set_origin e.Session.core expr.first;
  let constructor_meta, term =
    match placeholder with
    | Some pair -> pair
    | None ->
        let m = Term.meta_count e.core in
        (m, Metas.typed_meta e ctx expr.first expected)
  in
  e.constructor_obligations <-
    {
      Session.constructor_ctx = ctx;
      constructor_meta;
      constructor_placeholder = Session.eval e ctx term;
      constructor_type = expected;
      constructor_token = expr.first;
      constructor_candidates = [];
      constructor_operands =
        Session.Postponed_lambda
          {
            lambda = expr;
            lambda_tree = tree;
            lambda_scope = e.scope;
            lambda_fixities = e.fixities;
            lambda_notations = e.field_notations;
            lambda_erasing = e.erasing;
            lambda_compile_time = e.compile_time;
            lambda_instances = e.scoped_instances;
            lambda_operand = operand;
          };
    }
    :: e.constructor_obligations;
  term

(* In a branch function [λ x → f # x], the unknown type of x blocks
   instance field lookup. A later operand of the enclosing application
   can determine both the input and output types. *)
let open_map (e : Session.state) ctx expected =
  match Eval.force e.core expected with
  | Term.VPi ({ visibility = Term.Explicit; _ }, domain, body) -> (
      match Eval.force e.core domain with
      | Term.VFlex (m, _) when not (Term.meta_frozen e.core m) -> (
          let x = Term.VRigid (ctx.Context.level, []) in
          match Eval.force e.core (Eval.instantiate e.core body x) with
          | Term.VFlex (n, _) -> not (Term.meta_frozen e.core n)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* In [F # f ∙ η y], f may have a relation type whose projected
   operator still waits for the type of y. Let later operands constrain
   the relation before collecting instance fields for the action. *)
let waits_for_relation (e : Session.state) ctx = function
  | Mixfix.Leaf { Parse.form = Parse.Ident; first; last }
    when first = last && e.instance_obligations <> [] ->
      let index = Context.lookup ctx (Session.text e first) in
      index >= 0
      &&
      (Term.charge e.core (index + 1);
       match Eval.force e.core (List.nth ctx.types index) with
       | Term.VFlex (meta, args) ->
           Instances.projected e args
           && Option.is_some (Instances.find_instance e meta)
       | _ -> false)
  | _ -> false

(* In [f # top] the field and the action can both need the carrier
   supplied by the enclosing relation. Check the action after it. *)
let waits_for_action (e : Session.state) ctx expected = function
  | Mixfix.Leaf ({ Parse.form = Parse.Ident; _ } as field)
    when e.instance_obligations <> [] -> (
      match Eval.force e.core expected with
      | Term.VFlex (meta, _) when not (Term.meta_frozen e.core meta) -> (
          match Session.copied_field e ctx field with
          | Some (id, prefix) ->
              Session.copied_field_visibility e id prefix = Term.Instance
              && indexes_instance e meta
          | None -> false)
      | _ -> false)
  | _ -> false

(* A nested action can need instance fields from the implicit
   parameter of a dependent map. Its domain can be fixed by the
   result of the surrounding application. *)
let waits_for_map (e : Session.state) ctx expected =
  match Eval.force e.core expected with
  | Term.VPi ({ visibility = Term.Implicit; _ }, domain, body) -> (
      match Eval.force e.core domain with
      | Term.VFlex _ -> (
          let x = Term.VRigid (ctx.Context.level, []) in
          match Eval.force e.core (Eval.instantiate e.core body x) with
          | Term.VPi ({ visibility = Term.Explicit; _ }, input, _) -> (
              match Eval.force e.core input with
              | Term.VFlex
                  (_, Term.EApp { operand_raw = Term.VRigid (slot, []); _ } :: _)
                ->
                  slot = ctx.level
              | _ -> false)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* In [λ f → take (f {_})], a later operand can supply the type of f.
   Wait for its telescope before inserting any further hidden arguments.
   A forced retry goes straight through the normal application checker. *)
let waits_for_hidden_head (e : Session.state) ctx (expr : Parse.expr) =
  match expr.form with
  | Parse.Raw_app
      [
        { form = Parse.Ident; first; _ };
        { form = Parse.Braces { form = Parse.Underscore; _ }; _ };
      ] -> (
      let index = Context.lookup ctx (Session.text e first) in
      index >= 0
      &&
      match Eval.force e.core (List.nth ctx.types index) with
      | Term.VFlex _ -> true
      | _ -> false)
  | _ -> false
