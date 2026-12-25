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

(* The tree of a parenthesized application whose head is an overloaded
   constructor. *)
let rec constructor_application e ctx (expr : Parse.expr) =
  match expr.form with
  | Parse.Paren inner ->
      Term.tick e.Session.core;
      constructor_application e ctx inner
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

(* The type of an eliminator with a motive, a function and a source as its
   explicit arguments. *)
let rec eliminates_source core = function
  | Term.Pi ({ visibility = Term.Implicit; _ }, _, rest) ->
      Term.tick core;
      eliminates_source core rest
  | Term.Pi
      ( { visibility = Term.Explicit; _ },
        _,
        Term.Pi
          ( { visibility = Term.Explicit; _ },
            Term.Pi _,
            Term.Pi ({ visibility = Term.Explicit; _ }, _, _) ) ) ->
      true
  | _ -> false

let ends_in_pattern_lambda (expr : Parse.expr) =
  match expr.form with
  | Parse.Raw_app
      [ _; _; { form = Parse.Lambda ({ pattern = Some _; _ } :: _, _); _ } ] ->
      true
  | _ -> false

(* A parenthesized map needs its source argument and an overloaded
   path constructor needs the expected datatype. Keep a resolved
   prefix together with its last argument, preserving each operand. *)
let grouped_application e ctx (tree : Parse.expr Mixfix.tree) expected =
  let cubical = Options.cubical e.Session.options <> `None in
  (* Read [inner] as a global applied to two operands that [accepts]. *)
  let binary_prefix inner accepts =
    let prefix = Operators.tree_of e ctx inner in
    match global_application_tree e ctx prefix with
    | Some (_, id, [ _; _ ]) when accepts id -> Some prefix
    | _ -> None
  in
  match (tree, expected) with
  (* In [(rec prop λ (x , p) → … p i …) (source)] the source fixes
     the type of the pair, including whether p is a path. Keep all
     three explicit operands in the same application plan. *)
  | ( Mixfix.Apply
        ( Mixfix.Leaf { Parse.form = Parse.Paren inner; _ },
          ([ Mixfix.Leaf { form = Parse.Ident | Parse.Paren _; _ } ] as args) ),
      _ )
    when cubical && ends_in_pattern_lambda inner -> (
      let eliminator id =
        eliminates_source e.core (Term.global e.core id).type_
      in
      match binary_prefix inner eliminator with
      | Some prefix -> Mixfix.Apply (prefix, args)
      | None -> tree)
  | ( Mixfix.Apply
        ( Mixfix.Leaf { Parse.form = Parse.Paren inner; _ },
          ([ Mixfix.Leaf { form = (Parse.Ident | Parse.Paren _) as arg; _ } ] as
           args) ),
      Term.VDef (data, _) )
    when Option.is_some (Session.datatype_of e data) -> (
      let map =
        match (inner.form, arg) with
        | Parse.Raw_app [ _; _; _ ], Parse.Paren _ ->
            binary_prefix inner (binary_map e data)
        | _ -> None
      in
      let prefix =
        match map with
        | None when cubical -> constructor_application e ctx inner
        | map -> map
      in
      match prefix with
      | Some prefix -> Mixfix.Apply (prefix, args)
      | None -> tree)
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
      | Term.VFlex _, result ->
          Binders.waits_for_open_domain e ctx pattern result
      | Term.VBlocked (_, _, blocker), _ -> blocker >= 0
      | _ -> false)
  | _ -> false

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

let postpone_lambda ?placeholder ?operand ?tree e ctx (expr : Parse.expr)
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
            lambda_in = Session.lexical_state e;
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

(* In a signature with [f : A] for generalizable [f] and [A], another
   operand can fix the type of [f]. Check [f x] after it, as Agda does. A
   function type invented from [f x] alone may depend on [x]. *)
let waits_for_variable_type (e : Session.state) ctx
    (tree : Parse.expr Mixfix.tree) =
  match tree with
  | Mixfix.Apply
      (Mixfix.Leaf ({ Parse.form = Parse.Ident; first; last } as head), _ :: _)
    when Option.is_some e.generalizing
         && first = last
         && Context.lookup ctx (Session.text e first) < 0 -> (
      match Session.find_entity e head with
      | Some (Session.Generalizable index) -> (
          let _, type_ = e.hooks.generalize e index in
          match Eval.force e.core type_ with
          | Term.VFlex (meta, _) when not (Term.meta_frozen e.core meta) ->
              e.hooks.generalize_tree e ctx tree;
              true
          | _ -> false)
      | _ -> false)
  | _ -> false
