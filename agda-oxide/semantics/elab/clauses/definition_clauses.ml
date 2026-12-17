(* Termination sees through abstract and opaque blocks. Definitions
   from a NON_TERMINATING signature stay sealed. Reject mixed groups
   before disclosing any tree, including generated local helpers. *)
let end_group (e : Session.state) =
  if e.pending = [] && e.nesting = 0 && e.group <> [] then (
    (* All pending splits are now available. Discharge the saved body ranges
       before termination analysis inspects the instantiated clauses. *)
    (match e.deferred with
    | [] -> ()
    | ranges ->
        let due, others =
          List.partition
            (fun (id, _, _) ->
              id >= 0
              && List.exists
                   (fun (other, _) ->
                     Term.tick e.core;
                     id = other)
                   e.group)
            ranges
        in
        if due <> [] then (
          e.deferred <- others;
          Metas.finish_declaration e (Term.meta_count e.core)
            ~also:(List.map (fun (_, first, limit) -> (first, limit)) due)));
    (match e.cumulative_mutual with
    | None -> ()
    | Some mark as mutual ->
        e.cumulative_mutual <- None;
        Fun.protect
          ~finally:(fun () -> e.cumulative_mutual <- mutual)
          (fun () -> Metas.finish_declaration e mark));
    let group = e.group in
    e.group <- [];
    let captures = e.termination_captures in
    e.termination_captures <- [];
    (match group with
    | (first, _) :: (_ :: _ as rest) ->
        let marked id =
          match Session.Ids.find_opt e.session.seals id with
          | Some { Session.owner = Session.Non_terminating; _ } -> true
          | _ -> false
        in
        let sealed = marked first in
        List.iter
          (fun (id, token) ->
            if marked id <> sealed then
              Session.unsupported e token "NON_TERMINATING in a mutual group")
          rest
    | _ -> ());
    let disclosed =
      List.filter_map
        (fun (id, _) ->
          match Session.Ids.find_opt e.session.seals id with
          | Some { Session.owner = Session.Non_terminating; _ } -> None
          | Some seal when (Term.global e.core id).Term.sealed ->
              Session.disclose e id seal;
              Some id
          | _ -> None)
        group
    in
    e.session.shown <- disclosed @ e.session.shown;
    (* Agda's [termMutual] does nothing under --no-termination-check. *)
    if Options.termination_check e.options then (
      Fun.protect
        ~finally:(fun () -> Session.conceal e)
        (fun () ->
          if
            not
              (e.session.terminating_scope
              || List.exists
                   (fun (id, _) ->
                     Session.Ids.mem e.session.assumed_terminating id)
                   group)
          then Termination.check ~captures e group);
      (* Under --safe a closed proof has a canonical form: nothing can
         postulate it or reach it through a non-positive type. *)
      if Options.safe e.options then
        List.iter (fun (id, _) -> Eval.record_checked e.core id) group)
    else Session.conceal e;
    (* Agda's [checkProjectionLikeness_] examines only a completed
       singleton group. The kernel can then inspect its checked clauses. *)
    match group with
    | [ (id, _) ]
      when Options.projection_like e.options
           && (not
                 (Session.Ids.mem e.session.seals id
                 || Session.Ids.mem e.session.irrelevant id
                 || Session.Ids.mem e.session.not_projection_like id))
           && (not (Termination.returns_recursive_field e.core id))
           && (Options.termination_check e.options
              || not (Termination.consumes_recursive_field e.core id)) ->
        (Term.global e.core id).Term.projection_status <-
          Term.Projection_candidate
    | _ -> ());
  Positivity.close e;
  (* Observe coinductive clauses only after checking all recursive
     calls, including calls through an enclosing where block. *)
  if
    e.group = [] && e.pending = [] && e.nesting = 0 && e.coinductive_faces <> []
  then (
    let faces = List.rev e.coinductive_faces in
    e.coinductive_faces <- [];
    let mark = Term.meta_count e.core in
    List.iter (fun (head, face) -> Copatterns.check_boundary e head face) faces;
    Metas.finish_declaration e mark);
  Metas.remember_completed_group e

let[@zero_alloc strict] declaration_deferral e ~defer_metas =
  if defer_metas || e.Session.defer_local_types || Option.is_some e.field_record
  then Some true
  else None

type overlap = More_patterns | Specialized | Disjoint

let rec compare_patterns core earlier later =
  match (earlier, later) with
  | Session.P_as (_, _, earlier), _ -> compare_patterns core earlier later
  | _, Session.P_as (_, _, later) -> compare_patterns core earlier later
  | Session.P_con (left, left_fields, _), Session.P_con (right, right_fields, _)
    ->
      if List.exists (fun id -> List.mem id right) left then
        compare_arguments core left_fields right_fields
      else Disjoint
  | Session.P_literal (left, _), Session.P_literal (right, _) ->
      if Term.equal_literals left right then More_patterns else Disjoint
  | ( (Session.P_con _ | Session.P_literal _),
      (Session.P_var _ | Session.P_wild | Session.P_dot _) ) ->
      Specialized
  | Session.P_absurd _, _ | _, Session.P_absurd _ -> Disjoint
  | _ -> More_patterns

and compare_arguments core (earlier : Session.arg_pattern list)
    (later : Session.arg_pattern list) =
  Term.tick core;
  match (earlier, later) with
  | first :: earlier, second :: later
    when first.Session.visibility = second.Session.visibility
         && first.argument = second.argument -> (
      match compare_patterns core first.pattern second.pattern with
      | More_patterns -> compare_arguments core earlier later
      | (Specialized | Disjoint) as result -> result)
  | _ -> More_patterns

(* Abstraction has already assigned these patterns to telescope slots and
   absorbed variables and wildcards. Compare the remaining patterns in slot
   order, including a constructor in a position the later clause leaves free. *)
let rec compare_active core earlier later =
  Term.tick core;
  match (earlier, later) with
  | [], _ -> More_patterns
  | (_, first) :: _, (_, second) :: rest when second < first ->
      compare_active core earlier rest
  | (left, first) :: earlier, (right, second) :: later when first = second -> (
      match compare_patterns core left right with
      | More_patterns -> compare_active core earlier later
      | (Specialized | Disjoint) as result -> result)
  | (left, _) :: earlier, _ -> (
      match compare_patterns core left Session.P_wild with
      | More_patterns -> compare_active core earlier later
      | (Specialized | Disjoint) as result -> result)

let rec copy_clause (node : Session.node) =
  let catchall =
    match node.catchall with
    | Session.Needed token -> Session.Marked token
    | other -> other
  in
  {
    node with
    Session.catchall;
    Session.used = false;
    Session.children = List.map copy_clause node.children;
  }

(* A single inexact leaf justifies the pragma on the whole source clause. *)
let rec check_catchalls e id = function
  | [] -> ()
  | node :: rest ->
      (match node.Session.catchall with
      | Session.Marked token ->
          Session.warn e token UselessPragma
            ("Superfluous CATCHALL pragma\nwhen checking the definition of "
            ^ Term.short_name (Term.global e.Session.core id).Term.name)
      | Session.Unmarked | Session.Needed _ -> ());
      if node.children <> [] then check_catchalls e id node.children;
      check_catchalls e id rest

let rec wrap count tree =
  if count = 0 then tree else wrap (count - 1) (Term.Bind tree)

let close_clause_tree ~parameters ~definitions tree =
  wrap parameters
    (List.fold_left (fun tree term -> Term.Bound (term, tree)) tree definitions)

(* Agda.TypeChecking.Inlining checks the free variables of a single
   compiled Done body. Count the module parameters too, but not variables
   bound inside the body. A meta may acquire different uses later. *)
let auto_inline core owner tree =
  match Termination.inline_body 0 tree with
  | None | Some (0, _) -> false
  | Some (arity, body) ->
      Term.charge core arity;
      let seen = Bytes.make arity '\000' in
      let rec linear depth term =
        Term.tick core;
        let saved = Term.depth core in
        Term.enter core;
        let accepted =
          match term with
          | Term.Var index when index >= depth ->
              let slot = index - depth in
              if slot >= arity || Bytes.get seen slot <> '\000' then false
              else (
                Bytes.set seen slot '\001';
                true)
          | Term.Lam (_, body) -> linear (depth + 1) body
          | Term.Pi (binder, domain, body) ->
              binder.Term.tactic = None && linear depth domain
              && linear (depth + 1) body
          | Term.App (fn, argument) -> linear depth fn && linear depth argument
          | Term.Proj (record, _, _) -> linear depth record
          | Term.Sort
              (Term.Universe level | Term.Proposition level | Term.Strict level)
            ->
              linear depth level
          (* A recursive cycle must not unfold while its termination
             check is still pending. Only follow older definitions. *)
          | Term.Def id -> id < owner
          | Term.Meta _ -> false
          | Term.Var _ | Term.Con _ | Term.Lit _ | Term.Sort _ -> true
        in
        Term.restore_depth core saved;
        accepted
      in
      linear 0 body && Bytes.contains seen '\000'

let remember_captures (e : Session.state) id (ctx : Session.ctx) =
  if e.where_prefix > 0 && e.where_prefix <= ctx.level then
    let ctx = Context.truncate ctx e.where_prefix in
    if List.exists not ctx.bound then (
      Term.charge e.core ctx.level;
      let level = ref ctx.level in
      let values =
        List.rev_map2
          (fun bound value ->
            let value = Eval.force_operand e.core value in
            decr level;
            match value with
            | Term.VRigid (slot, []) when slot = !level -> None
            | _ when bound -> None
            | _ -> Some value)
          ctx.bound ctx.env
      in
      if List.exists Option.is_some values then
        e.termination_captures <-
          (id, Iarray.of_list values) :: e.termination_captures)

(* Agda counts variables after reducing projections and unfolding earlier
   inline definitions. Our clauses still apply fields to inferred record
   parameters, which can mention the whole telescope. Recognize only a
   chain of projections selecting the final binder or waiting for that one
   argument. All other binders are then unused. Keep the original clause
   for checking any calls in discarded arguments during inlining. *)
let forwards_projection e owner tree =
  let core = e.Session.core in
  let remaining = ref 64 in
  let step () =
    if !remaining = 0 then false
    else (
      decr remaining;
      Term.tick core;
      true)
  in
  let rec selector owner count tree =
    if not (step ()) then None
    else
      match tree with
      | Term.Bind rest -> selector owner (count + 1) rest
      | Term.Body body when count > 0 -> (
          match receiver owner body with
          | Some `Applied when count > 1 -> Some count
          | Some `Missing -> Some (count + 1)
          | _ -> None)
      | _ -> None
  and receiver owner term =
    let rec call given fn =
      if not (step ()) then None
      else
        match fn with
        | Term.App (fn, _) -> call (given + 1) fn
        | Term.Def id when id >= 0 && id < owner -> (
            let arity =
              match Session.projection_site e id with
              | Some (origin, position) when origin = id -> Some (position + 1)
              | _ when Session.Ids.mem e.session.inline id -> (
                  match (Term.global core id).definition with
                  | Term.Function { tree = Some tree; _ } -> selector id 0 tree
                  | _ -> None)
              | _ -> None
            in
            match (arity, term) with
            | Some needed, _ when needed = given + 1 -> Some `Missing
            | Some needed, Term.App (_, arg) when needed = given -> (
                match arg with
                | Term.Var 0 -> Some `Applied
                | _ when receiver owner arg = Some `Applied -> Some `Applied
                | _ -> None)
            | _ -> None)
        | _ -> None
    in
    call 0 term
  in
  Option.is_some (selector owner 0 tree)

let unsupported_inline e =
  Session.unsupported e
    (Term.origin e.Session.core)
    "copattern translation of an inline non-eta record constructor"

(* Agda's recordRHSToCopatterns changes definitional equality for non-eta
   constructors. Keep the checked fields behind projections. Open the
   result while enclosing copatterns are still installed: an earlier
   field may need to reduce to reveal this record. *)
let inline_record e id view tree =
  let core = e.Session.core in
  let refuse () = unsupported_inline e in
  let arity, body =
    match Termination.inline_body 0 tree with
    | Some pair -> pair
    | None -> refuse ()
  in
  (* A variable or literal cannot hide a recursive call or a nested
     constructor translation. Splits and other field bodies need their
     own termination and coverage checks. *)
  let rec collect fields = function
    | Term.App (fn, ((Term.Var _ | Term.Lit _) as field)) ->
        Term.tick core;
        collect (field :: fields) fn
    | Term.Con con
      when fields <> []
           && Interface.constructor_mode view con = Interface.Inline_non_eta ->
        ((Session.constructor_of e con).Term.datatype, Array.of_list fields)
    | _ -> refuse ()
  in
  let record, values = collect [] body in
  let owner = Term.global core id in
  let ctx, result =
    Copatterns.open_result e (Context.empty ()) owner.type_value
  in
  let info, parameters =
    match result with
    | Term.VDef (data, spine) when data = record && ctx.level = arity -> (
        match Session.datatype_of e data with
        | Some info when Array.length info.projections = Array.length values ->
            ( info,
              Context.take info.parameters (Session.arguments_of_spine e spine)
            )
        | _ -> refuse ())
    | _ -> refuse ()
  in
  Session.warn e (Term.origin core) InlineNoExactSplit
    "Exact splitting is enabled, but the clause is no longer a definitional \
     equality because it was translated to a copattern match";
  let self = Eval.eval core ctx.env body in
  let field index =
    Term.charge core (arity + info.parameters + 1);
    if Term.irrelevant_field info index then Term.erased
    else
      let projection = Term.global core info.projections.(index) in
      let type_ =
        List.fold_left (Session.instantiate_pi e) projection.type_value
          (parameters @ [ self ])
      in
      e.auxiliaries <- e.auxiliaries + 1;
      let name =
        Printf.sprintf "%s-inline-%d" (Term.short_name owner.name) e.auxiliaries
      in
      let aux =
        Session.add_function e ctx name (Eval.quote_signature core arity type_)
      in
      Session.install e aux (wrap arity (Term.Body values.(index)));
      aux
  in
  let fields = Iarray.init (Array.length values) field in
  wrap arity (Term.Copattern { record; fields })

let translate_inline_constructors e id tree =
  let core = e.Session.core in
  let view = e.session.view in
  let exception Translate in
  (* Eta expansion may solve a goal with a constructor abstracted over
     its context. A fixed unmarked head stays unmarked under substitution.
     Stop at variables and projections, and leave marked wrappers to the
     conservative refusal since their fields could need translation. *)
  let unmarked con =
    Interface.constructor_mode view con = Interface.Not_inline
  in
  (* A macro can solve one goal by applying another solved goal to
     the local parameters. Instantiation follows those substitutions,
     but does not unfold a named function to look for a constructor. *)
  let rec unmarked_head aliases term =
    Term.tick core;
    match term with
    | Term.App (fn, _) | Term.Lam (_, fn) -> unmarked_head aliases fn
    | Term.Con con -> unmarked con
    | Term.Def id -> id >= 0 && Option.is_none (Session.projection_site e id)
    | Term.Meta id when aliases > 0 -> (
        match core.Term.metas.(id).Term.solution with
        | Some (Term.VLam (_, closure)) ->
            unmarked_head (aliases - 1) closure.body
        | _ -> false)
    | _ -> false
  in
  let rec head term =
    Term.tick core;
    match term with
    | Term.App (fn, _) | Term.Lam (_, fn) -> head fn
    | Term.Con id -> (
        match Interface.constructor_mode view id with
        | Interface.Inline_non_eta -> raise Translate
        | Interface.Inline_eta -> true
        | Interface.Not_inline -> false)
    | Term.Meta id -> (
        (* Inferred type fields of eta wrappers often retain a solved meta.
           A datatype head or a sort cannot reduce to a constructor. *)
        match core.Term.metas.(id).Term.solution with
        (* Agda instantiates the clause before translating constructor
           heads. An open goal has no constructor at this point. A later
           use of a local definition can solve it, and ordinary goal
           checking still rejects an unresolved hole. *)
        | None -> false
        | Some (Term.VCon (con, _)) when unmarked con -> false
        | Some (Term.VLam (_, closure)) when unmarked_head 32 closure.body ->
            false
        | Some (Term.VSort _ | Term.VPi _ | Term.VLit _) -> false
        | Some (Term.VDef (data, _))
          when Option.is_some (Session.datatype_of e data) ->
            false
        | _ -> unsupported_inline e)
    | _ -> false
  in
  (* Expanding an eta constructor may expose a marked non-eta field. *)
  let rec fields term =
    Term.tick core;
    match term with
    | Term.App (fn, arg) ->
        if head arg then fields arg;
        fields fn
    | Term.Lam (_, body) -> fields body
    | _ -> ()
  in
  let rec visit tree =
    Term.tick core;
    match tree with
    | Term.Body term -> if head term then fields term
    | Term.Bind rest | Term.Bound (_, rest) -> visit rest
    | Term.Split { branches; _ } ->
        Iarray.iter (Option.iter (fun (_, branch) -> visit branch)) branches
    | Term.Split_literal { cases; fallback; _ } ->
        Iarray.iter (fun (_, branch) -> visit branch) cases;
        visit fallback
    | Term.Copattern _ | Term.Unreachable -> ()
  in
  try
    visit tree;
    tree
  with Translate -> inline_record e id view tree

let install_function e id parameters tree =
  let tree = wrap parameters tree in
  (* Agda keeps the original clauses of an explicitly inline function,
     even when its RHS returns an inline record constructor. *)
  let tree =
    if
      Interface.has_inline_non_eta e.Session.session.view
      && not (Session.Ids.mem e.session.inline id)
    then translate_inline_constructors e id tree
    else tree
  in
  Session.install e id tree;
  if
    Options.auto_inline e.Session.options
    && (not e.shadowing)
    && (auto_inline e.core id tree || forwards_projection e id tree)
  then Session.Ids.replace e.session.inline id ()

let compile_with_mode ?postpone e mode problem =
  let outer = e.Session.clause_mode in
  e.clause_mode <- mode;
  Fun.protect
    (fun () -> Clauses.compile ?postpone e problem)
    ~finally:(fun () -> e.clause_mode <- outer)

(* A clause excluded by coverage still has to type check under its own
   patterns. Check it independently and keep the original decision tree. *)
let check_unreachable_clauses ~postpone e (p : Session.problem) =
  match p.rows with
  | [] -> ()
  | [ row ] when row.Session.rhs.node.Session.used -> ()
  | _ ->
      let checked =
        List.filter_map
          (fun (row : Session.row) ->
            let node = row.rhs.node in
            if (not node.Session.used) && Clauses.absurd_row row then (
              (* An unreachable absurd clause is checked as a reachable one
                 is: each absurd pattern must have no case. *)
              Clauses.check_absurd_clauses ~postpone e
                { p with Session.rows = [ row ] };
              Some (node, node.token))
            else if
              node.Session.used || node.body = None || node.children <> []
              || node.where_ <> None || node.withs <> [] || node.rewrites <> []
              || node.using_ <> []
            then None
            else
              let isolated = copy_clause node in
              let isolated_row =
                {
                  row with
                  Session.rhs = { row.rhs with Session.node = isolated };
                }
              in
              ignore
                (compile_with_mode ~postpone e (Session.Partial p.owner)
                   { p with Session.rows = [ isolated_row ] });
              if isolated.Session.used then
                let token =
                  match row.rest with
                  | pattern :: _ when node.token = p.owner_token ->
                      pattern.Session.origin
                  | _ -> node.token
                in
                Some (node, token)
              else None)
          p.rows
      in
      List.iter
        (fun (node, token) ->
          Session.warn e token UnreachableClauses "Unreachable clause";
          node.Session.used <- true)
        checked

(* An earlier decision-tree split can specialize variables captured by a
   rewrite, a local where block, or an inferred pattern lambda. Check the
   source clause under its own patterns and call it from selected branches. *)
let compile_clause_bodies ?(postpone = false) ~parameters ?(definitions = [])
    (e : Session.state) (p : Session.problem) =
  let global = Term.global e.core p.owner in
  (* Only a later clause can need its own helper after specialization. *)
  match p.rows with
  | [] | [ _ ] -> Clauses.compile ~postpone e p
  | _ :: later as rows -> (
      let rec rewrites (node : Session.node) =
        node.rewrites <> [] || List.exists rewrites node.children
      in
      let rec has_pattern_lambda (expr : Parse.expr) =
        Term.tick e.core;
        match expr.form with
        | Parse.Ext_lambda _ -> true
        | Parse.Raw_app atoms -> List.exists has_pattern_lambda atoms
        | Parse.Paren expr
        | Parse.Braces expr
        | Parse.Double_braces expr
        | Parse.Named (_, expr) ->
            has_pattern_lambda expr
        | _ -> false
      in
      let needs_helper (node : Session.node) =
        rewrites node
        ||
        match node.body with
        | Some body
          when p.boundaries = [] && node.withs = [] && node.using_ = [] -> (
            match node.where_ with
            | Some (Parse.Local_where _) -> true
            | None -> has_pattern_lambda body
            | Some (Parse.Named_where _) -> false)
        | _ -> false
      in
      let specialized (earlier : Session.row) (later : Session.row) =
        match compare_active e.core earlier.active later.active with
        | Specialized -> true
        | Disjoint -> false
        | More_patterns ->
            compare_arguments e.core earlier.rest later.rest = Specialized
      in
      let rec scan prior helpers = function
        | [] -> helpers
        | row :: rest -> (
            let node = row.Session.rhs.node in
            match node.where_ with
            | Some (Parse.Named_where _) -> helpers
            | _ ->
                let helpers =
                  if
                    needs_helper node
                    && List.exists
                         (fun earlier -> specialized earlier row)
                         prior
                  then (
                    let cloned = copy_clause node in
                    let row =
                      {
                        row with
                        Session.rhs = { row.rhs with Session.node = cloned };
                      }
                    in
                    e.auxiliaries <- e.auxiliaries + 1;
                    let name =
                      Printf.sprintf "%s-clause-%d"
                        (Term.short_name global.Term.name)
                        e.auxiliaries
                    in
                    let helper =
                      Term.add_global e.core ~name:(Session.qualified e name)
                        ~type_:global.type_ ~type_value:global.type_value
                        (Term.Function
                           {
                             Term.tree = None;
                             Term.constant = None;
                             Term.builtin = None;
                           })
                    in
                    let tree =
                      compile_with_mode e (Session.Partial helper)
                        {
                          p with
                          Session.rows = [ row ];
                          Session.owner = helper;
                          Session.owner_token = node.token;
                        }
                    in
                    (match Patterns.unused_node [ cloned ] with
                    | Some node ->
                        Session.fail e node.token
                          "this clause is unreachable and was not checked"
                    | None -> ());
                    Session.install e helper
                      (close_clause_tree ~parameters ~definitions tree);
                    if parameters = p.ctx.level then
                      remember_captures e helper p.ctx;
                    e.group <- (helper, node.token) :: e.group;
                    (node, helper) :: helpers)
                  else helpers
                in
                scan (row :: prior) helpers rest)
      in
      let helpers =
        if List.exists (fun row -> needs_helper row.Session.rhs.node) later then
          scan [] [] rows
        else []
      in
      match helpers with
      | [] -> Clauses.compile ~postpone e p
      | _ ->
          compile_with_mode ~postpone e
            (Session.Uses_clause_functions
               {
                 owner = p.owner;
                 parameters;
                 initial_level = p.ctx.level;
                 helpers;
               })
            p)
