(* Running metaprograms: Agda's [unquote] and its interpreter of the TC
   monad, [Agda.TypeChecking.Unquote]. A TC computation is a value whose
   head is one of the operations that Agda.Builtin.Reflection binds; the
   interpreter reduces it to that head and performs the operation. Every
   term it builds from a reflected term is checked by the ordinary
   elaborator, so unquoting never bypasses the checker. Each step is charged
   to the core's step budget, which bounds the work, and an exhausted budget
   stays a resource failure. An operation that agx does not implement is
   refused as unsupported. *)

include Reflection_values
include Reflected_terms
include Reflection_declarations
include Reflection_queries
include Tc_interpreter

let start e ctx token =
  let module Values = Reflection_values in
  let unit_type = Values.need e token "UNIT" in
  {
    e;
    token;
    kit = Quotation.kit e token ~outer:ctx.Context.level;
    holes = ref (Session.Generated.of_list []);
    queried = ref (-1, None);
    local_domains = ref (Session.Generated.of_list []);
    unit = (Term.datatype_info e.Session.core unit_type).Term.constructors.(0);
    operations =
      List.filter_map
        (fun operation ->
          Option.map (fun id -> (id, operation)) (Session.builtin e operation))
        Pragmas.reflection_operations;
    pattern_lambda = lazy (Values.need e token "AGDATERMEXTLAM");
    withheld = ref false;
    stand_ins = Hashtbl.create 4;
    normalising = ref false;
    excluded = No_exclusions;
    strict = false;
    speculating = false;
    origin = ctx;
    inserted = [];
    generation = lazy (Reflection_declarations.new_generation ~tactic:true);
    owns_trials = Option.is_none e.core.solution_trail;
    catching = ref 0;
    handled = false;
    clause = None;
  }

let capture_operands e (execute @ local) =
  match Session.builtin e "AGDATCMQUOTETERM" with
  | Some quotation ->
      Eval.with_operand_capture
        ?omega_quotation:(Session.builtin e "AGDATCMQUOTEOMEGATERM")
        e.Session.core ~quotation
        ~return:(Session.builtin e "AGDATCMRETURN")
        execute
  | None -> execute ()

let check_generated r generation =
  let e = r.e and token = r.token in
  (* Agda's [isDefined] for each name the declaration told. *)
  List.iter
    (fun id ->
      let spelling = Reflection_declarations.spelling_of r id in
      if Hashtbl.mem generation.reserved id then
        Session.fail e token ("Unbound name: " ^ spelling)
      else
        match (Term.global e.Session.core id).Term.definition with
        | Term.Function { Term.tree = None; _ } when Session.is_pending e id ->
            Session.fail e token ("Missing definition for " ^ spelling)
        | Term.Datatype { Term.defined = false; _ } ->
            (* Agda uses such a datatype like a postulate. *)
            Session.unsupported e token
              ("a reflected datatype without constructors: " ^ spelling)
        | _ -> ())
    (List.rev generation.told)

(* Keep other instance goals pending. A second binder tactic may itself
   need to see an unsolved instance. Retain the recorded terms of nested
   witnesses, including their hidden lambda binders. *)
let quoted_instance (r : Reflection_values.run) (ctx : Context.t) first_meta m
    spine instance ty =
  let e = r.e in
  let core = e.core in
  let unavailable () =
    Session.unsupported e r.token "quotation of a blocked instance"
  in
  let owned, earlier =
    List.partition
      (fun goal ->
        Term.tick core;
        Metas.instance_meta goal >= first_meta)
      e.instance_obligations
  in
  e.instance_obligations <- owned;
  Fun.protect
    ~finally:(fun () ->
      e.instance_obligations <- e.instance_obligations @ earlier)
    (fun () -> Metas.settle_pending ~defer:true e);
  let witness id args =
    match Session.Ids.find_opt e.session.instance_terms id with
    | Some (count, term) when List.compare_length_with args count = 0 ->
        Some (Quotation.substitute core args term)
    | _ -> None
  in
  let expand head args =
    match head with
    | Term.Meta id when id >= first_meta -> witness id (List.rev args)
    | _ -> None
  in
  let variable = function
    | Term.EApp arg -> (
        match Eval.force_operand core arg with
        | Term.VRigid (i, []) when i >= 0 && i < ctx.level ->
            Term.var (ctx.level - 1 - i)
        | _ -> unavailable ())
    | _ -> unavailable ()
  in
  match witness m (List.map variable spine) with
  | None -> unavailable ()
  | Some term -> (
      let term =
        Quotation.map_variables ~expand core (fun d i -> Term.var (d + i)) term
      in
      let term, numbers =
        Quotation.instance_source e r.token ctx.level ctx.env term
      in
      if
        not
          (Unify.convertible core ctx.level instance (Session.eval e ctx term))
      then unavailable ();
      let kit = { r.kit with instance_binders = true } in
      match Reflection_domains.instance_term r ctx kit term ty with
      | Some source ->
          let source =
            if numbers then Reflection_domains.withhold_numbers r ctx source
            else source
          in
          Session.eval e ctx source
      | None -> unavailable ())

(* A final omitted tactic can explicitly block on an instance whose
   carrier is determined by the result path. Try both the family and
   endpoints transactionally before retrying that instance. *)
let path_result (e : Session.state) ctx hole = function
  | Some (closure, expected) when Options.cubical e.options <> `None -> (
      let result = Eval.instantiate e.core closure (Session.eval e ctx hole) in
      match (Session.path_type e result, Session.path_type e expected) with
      | Some _, Some _ ->
          Unify.try_equate e.core ctx.Context.level result expected
      | _ -> false)
  | _ -> false

(* Only the initial bind prefix is replayable. A tactic can ask for an
   earlier instance and immediately block on that same meta. Keep its
   argument list opaque during this probe. No TC operation is executed. *)
let waiting_instance (r : Reflection_values.run) ctx result hole computation =
  let e = r.e in
  let core = e.core in
  let inspect value =
    Term.tick core;
    match Eval.force core value with
    | Term.VDef (id, spine) ->
        (List.assoc_opt id r.operations, Reflection_values.arguments r spine)
    | _ -> (None, [])
  in
  let waits next m =
    let meta = Term.Lit (Term.Metavariable m) in
    let reflected =
      Session.eval e ctx
        (Quotation.construct r.kit.meta [ meta; Term.Def Term.erased ])
    in
    match inspect (Eval.apply core next reflected) with
    | Some "AGDATCMBLOCK", [ _; _; blocker ] -> (
        match Eval.force core blocker with
        | Term.VCon (id, [ arg ])
          when Some id = Session.builtin e "AGDABLOCKERMETA" -> (
            match Eval.force_operand core arg with
            | Term.VLit (Term.Metavariable id) -> id = m
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  let rec prefix fuel (continuations : Reflection_declarations.continuation)
      value =
    match (inspect value, continuations) with
    | (Some "AGDATCMBIND", [ _; _; _; _; first; next ]), _ when fuel > 0 ->
        prefix (fuel - 1) (Then (next, continuations)) first
    | ( (Some "AGDATCMQUOTETERM", [ _; ty; (Term.VFlex (m, spine) as instance) ]),
        Then (next, _) )
      when (not (Term.meta_solved core m)) && waits next m ->
        let first_meta = Term.meta_count core in
        if
          not
            (Instances.resolve_blocker e m
            || (path_result e ctx hole result && Instances.resolve_blocker e m)
            )
        then None
        else
          Some
            (quoted_instance r ctx first_meta m spine instance ty, continuations)
    | _ -> None
  in
  prefix 8 Done computation

(* Agda's [unquoteTactic]: run [tactic] on [hole], a new metavariable of
   [type_] applied to the context, reflected as [meta x []]. *)
let execute_on_hole ~omitted ~result r ctx (tactic @ local) hole type_ =
  let e = r.e in
  let module Values = Reflection_values in
  let reflected = reflect_hole r ctx hole type_ in
  let execute () =
    let resumed =
      if
        omitted
        && e.instance_obligations <> []
        && Option.is_none e.core.solution_trail
        && Option.is_none e.core.operand_capture
      then waiting_instance r ctx result hole (tactic reflected)
      else None
    in
    capture_operands e (fun () ->
        match resumed with
        | Some (source, rest) ->
            ignore (Tc_interpreter.proceed r ctx source rest)
        | None -> ignore (Tc_interpreter.run r ctx (tactic reflected) Done));
    if Lazy.is_val r.generation then check_generated r (Lazy.force r.generation)
  in
  let generated = e.Session.generated in
  Fun.protect
    ~finally:(fun () -> e.generated <- generated)
    (fun () ->
      try execute () with
      | Values.Failed message -> Session.fail e r.token message
      | Values.Commit_after_definition ->
          Session.fail e r.token Values.commit_error) [@nontail]

let run_on_hole r ctx (tactic @ local) hole type_ =
  execute_on_hole ~omitted:false ~result:None r ctx tactic hole type_ [@nontail]

(* The tactic of an omitted argument. *)
let run_tactic ~result e ctx token tactic hole type_ =
  execute_on_hole ~omitted:true ~result (start e ctx token) ctx
    (Eval.apply e.Session.core tactic)
    hole type_

(* [unquote tactic] against [expected]: the tactic, of type [Term → TC ⊤], is
   run on a new hole of type [expected], which is the result. *)
let unquote e ctx token tactic expected =
  let tactic =
    Expression.check_tree e ctx tactic
      (Session.eval e ctx (Quotation.tactic_type e token))
  in
  let r = start e ctx token in
  let hole = Metas.typed_meta e ctx token expected in
  run_on_hole r ctx
    (Eval.apply_tactic e.Session.core ctx.Context.env tactic)
    hole expected;
  hole

(* Only recognize an explicit request to block on the inferred goal.
   Follow the initial binds without executing any other TC operations.
   A tactic that rejects a flexible goal must not see its later solution. *)
let blocks_on_goal (r : Reflection_values.run) ctx tactic hole target =
  let core = r.e.core in
  let operation value =
    Term.tick core;
    match Eval.force core value with
    | Term.VDef (id, spine) ->
        (List.assoc_opt id r.operations, Reflection_values.arguments r spine)
    | _ -> (None, [])
  in
  let reflected meta =
    Session.eval r.e ctx
      (Term.App
         ( Term.App (Term.Con r.kit.meta, Term.Lit (Term.Metavariable meta)),
           Term.Con r.kit.nil ))
  in
  let rec blocked fuel computation =
    if fuel = 0 then false
    else
      match operation computation with
      | Some "AGDATCMBIND", [ _; _; _; _; first; _ ] -> blocked (fuel - 1) first
      | Some "AGDATCMBLOCK", [ _; _; arg ] -> (
          match Reflection_values.view r arg with
          | Term.VCon (id, [ m ])
            when Some id = Session.builtin r.e "AGDABLOCKERMETA" -> (
              match Eval.force_operand core m with
              | Term.VLit (Term.Metavariable meta) -> meta = target
              | _ -> false)
          | _ -> false)
      | _ -> false
  in
  let h = reflected hole in
  match operation (Eval.apply_tactic core ctx.Context.env tactic h) with
  | Some "AGDATCMWITHNORMALISATION", [ _; _; flag; body ]
    when Reflection_queries.boolean r flag -> (
      match operation body with
      | Some "AGDATCMBIND", [ _; _; _; _; first; next ] -> (
          match operation first with
          | Some "AGDATCMINFERTYPE", [ arg ] when arg == h ->
              blocked 8 (Eval.apply core next (reflected target))
          | _ -> false)
      | _ -> false)
  | _ -> false

(* A metavariable applied to further arguments would need those
   arguments in its reflected spine. Only handle the original hole. *)
let bare_goal (e : Session.state) target spine =
  List.for_all (function Term.EApp _ -> true | _ -> false) spine
  && List.exists
       (fun (o : Session.obligation) ->
         Term.tick e.core;
         match o.obligation_meta with
         | Term.VFlex (m, args) when m = target ->
             List.compare_lengths spine args = 0
         | _ -> false)
       e.obligations

(* Agda's application of a macro: [m a₁ … aₙ] is [unquote (m a₁' … aₖ')]
   applied to [aₖ₊₁ … aₙ], where [a₁ … aₖ] are the arguments that fill the
   macro's telescope without its last argument, the hole. An argument whose
   domain is written [Term] is [quoteTerm aᵢ], one whose domain is [Name] is
   [quote aᵢ], and others are as written. [expected] is the type of the
   result when no arguments are left. *)
let macro e ctx token entity trees expected =
  let r = start e ctx token in
  let id, prefix =
    match entity with
    | Session.Global { id; prefix; _ } -> (id, min prefix ctx.Context.level)
    | _ -> raise (Term.Internal "a macro is a global")
  in
  let term_type = Session.builtin e "AGDATERM"
  and name_type = Session.builtin e "QNAME" in
  (* Expose closed aliases at the head of the telescope. In [Name → Tactic]
     the final hole is inside [Tactic]. Keep argument domains as written,
     since an alias for [Name] or [Term] does not request quotation. *)
  let rec telescope skip reversed = function
    | Term.Def id -> (
        Term.tick e.core;
        match Term.global e.core id with
        | {
         Term.sealed = false;
         definition =
           Term.Function
             { Term.tree = Some (Term.Body body); builtin = None; _ };
         _;
        } ->
            telescope skip reversed body
        | _ -> reversed)
    | Term.Pi (binder, domain, codomain) ->
        if skip > 0 then telescope (skip - 1) reversed codomain
        else telescope 0 ((binder, domain) :: reversed) codomain
    | _ -> reversed
  in
  let quoting (domain : Term.term) (argument : Operators.argument) =
    match (domain, argument.arg_tree) with
    | Term.Def found, tree when Some found = term_type ->
        {
          argument with
          arg_checker =
            Some
              (fun ctx expected ->
                let term, type_ = Expression.infer_tree e ctx tree in
                if
                  e.core.solution_trail = None
                  && e.core.operand_capture = None
                  && e.obligations <> []
                then Metas.settle_pending ~defer:true e;
                let reflected, reflected_type =
                  Quotation.quote_term
                    ~withhold:(fun () ->
                      Session.quote e ctx
                        (Reflection_values.withhold r ctx
                           (Session.eval e ctx term)
                           (lazy type_)))
                    e ctx token term type_
                in
                Session.unify e ctx token reflected_type expected;
                reflected);
        }
    | Term.Def found, Mixfix.Leaf name when Some found = name_type ->
        {
          argument with
          arg_checker =
            Some
              (fun ctx expected ->
                let literal, type_ = Heads.name_literal e ctx token name in
                Session.unify e ctx token type_ expected;
                Term.Lit literal);
        }
    | Term.Def found, _ when Some found = name_type ->
        Session.fail e token "quote: not a defined name"
    | _, Mixfix.Leaf atom ->
        (* A macro can determine both ends of a function through checkType
           on its hole. Checking a pair pattern too soon would fix the
           result family using projections of the input. *)
        let rec inside (expr : Parse.expr) =
          match expr.form with
          | Parse.Paren inner -> inside inner
          | Parse.Lambda
              ( { pattern = Some _; visibility = Explicit; type_ = None; _ } :: _,
                _ ) ->
              {
                argument with
                arg_checker =
                  Some
                    (fun ctx expected ->
                      if Expression.waits_for_telescope e ctx expected then
                        Expression.postpone_lambda e ctx expr expected
                      else Expression.check e ctx expr expected);
              }
          | _ -> argument
        in
        inside atom
    | _ -> argument
  in
  (* Agda's [insertImplicit]: a hidden binder that no argument names is
     skipped; an argument that fits no binder ends the macro's arguments. *)
  let rec split binders (trees : Parse.expr Mixfix.tree list) taken =
    match (binders, trees) with
    | [], _ | _, [] -> (List.rev taken, trees)
    | ((binder : Term.binder), domain) :: rest, tree :: later -> (
        let argument = Operators.argument_of e tree in
        let fits =
          argument.arg_visibility = binder.Term.visibility
          &&
          match argument.arg_name with
          | None -> true
          | Some name -> String.equal name binder.name
        in
        if fits then split rest later (quoting domain argument :: taken)
        else
          match binder.visibility with
          | Term.Explicit -> (List.rev taken, trees)
          | Term.Implicit | Term.Instance -> split rest trees taken)
  in
  let arguments, rest =
    match telescope prefix [] (Term.global e.Session.core id).Term.type_ with
    | _hole :: parameters -> split (List.rev parameters) trees []
    | [] -> ([], trees)
  in
  let head, head_type =
    match Heads.head_of_entity e ctx token entity with
    | Head_term (term, type_) -> (term, type_)
    | _ -> raise (Term.Internal "a macro is a global")
  in
  let fresh = e.constructor_obligations = [] && e.instance_obligations = [] in
  let tactic =
    Heads.check_application ~check:Expression.check_argument
      ~apply:Expression.apply_arguments e ctx token head head_type arguments
      (Session.eval e ctx (Quotation.tactic_type e token))
  in
  let tactic =
    Reflection_holes.inferred_argument e ctx token arguments tactic
  in
  (* Resolve instances for callback projections and constructor arguments.
     Replay only queues started by the macro application. *)
  if
    fresh
    && e.instance_obligations <> []
    && e.core.solution_trail = None
    && e.core.operand_capture = None
    && not (Eval.rewriting_active e.core)
  then
    if e.constructor_obligations <> [] then Metas.settle_pending ~defer:true e
    else if arguments <> [] then ignore (Metas.settle_instances e);
  match (expected, rest) with
  | Some expected, [] ->
      (* An equality endpoint may depend on a postponed family equation or
         project from an instance whose carrier a later operand fixed.
         Resolve those constraints before the macro reflects the goal. *)
      if
        (e.instance_obligations <> []
        || Term.postponed e.core <> []
        || (e.operand_goal <> None && e.obligations <> []))
        && e.core.solution_trail = None
        && e.core.operand_capture = None
        && (not (Eval.rewriting_active e.core))
        && (Option.is_some e.operand_goal
           || Option.is_some (Session.path_type e expected)
           ||
           match Eval.force e.core expected with
           | Term.VDef (id, _) -> Session.builtin e "EQUALITY" = Some id
           | _ -> false)
      then
        if Term.postponed e.core <> [] then Metas.settle_pending ~defer:false e
        else if e.operand_goal <> None && e.obligations <> [] then
          Metas.settle_pending ~defer:true e
        else ignore (Metas.settle_instances e);
      let m = Term.meta_count e.core in
      let hole = Metas.typed_meta e ctx token expected in
      let atom = { Parse.first = token; last = token; form = Parse.Ident } in
      (match Eval.force e.core expected with
      | Term.VFlex (target, Term.EApp _ :: Term.EApp _ :: _)
        when trees = []
             && e.core.solution_trail = None
             && e.core.operand_capture = None
             && (not
                   (Term.meta_frozen e.core target
                   || Eval.rewriting_active e.core))
             && (match e.operand_goal with
                | Some (origin, _, _) -> origin = token
                | _ -> false)
             && (match Session.find_entity e atom with
                | Some (Session.Global { id = found; _ }) -> id = found
                | _ -> false)
             && Reflection_trials.blocks_on_relation r ctx tactic hole expected
                  target ->
          ignore
            (Expression.postpone_lambda ?operand:e.operand_goal
               ~placeholder:(m, hole) e ctx atom expected)
      | Term.VFlex (target, spine)
        when trees = []
             && e.core.solution_trail = None
             && e.core.operand_capture = None
             && bare_goal e target spine
             && (match Session.find_entity e atom with
                | Some (Session.Global { id = found; _ }) -> id = found
                | _ -> false)
             && blocks_on_goal r ctx tactic m target ->
          ignore
            (Expression.postpone_lambda ~placeholder:(m, hole) e ctx atom
               expected)
      | _ ->
          (* Explicit macro arguments have already been quoted in their
             original scope. Only remap a closed tactic. *)
          let r =
            if trees = [] then
              {
                r with
                kit = { r.kit with order = Quotation.context_order e ctx };
              }
            else r
          in
          run_on_hole r ctx
            (Eval.apply_tactic e.core ctx.env tactic)
            hole expected);
      (hole, expected)
  | _ ->
      (* Agda's [unquote v a b]: the hole is a function of new types, the
         arguments are checked against them, and then the tactic runs. *)
      let rest = List.map (Operators.argument_of e) rest in
      let rec telescope inner = function
        | [] -> Session.fresh_meta e inner
        | (argument : Operators.argument) :: later ->
            let binder =
              {
                (Term.explicit "x") with
                Term.visibility = argument.arg_visibility;
              }
            in
            let domain =
              Metas.typed_meta e inner token
                (Term.VSort
                   (Sizes.open_sort e (Metas.fresh_universe_level e inner)))
            in
            Term.Pi
              ( binder,
                domain,
                telescope
                  (Session.bind e inner "x" binder
                     (Session.eval e inner domain))
                  later )
      in
      let hole_type = Session.eval e ctx (telescope ctx rest) in
      let hole = Metas.typed_meta e ctx token hole_type in
      let applied, type_ =
        Expression.apply_arguments e ctx token hole hole_type rest
      in
      (* As Agda checks the application against the type, before the
         tactic runs. *)
      Option.iter (Session.unify e ctx token type_) expected;
      run_on_hole r ctx (Eval.apply_tactic e.core ctx.env tactic) hole hole_type;
      (applied, type_)

(* [TC ⊤]. *)
let tc_unit e token =
  let module Values = Reflection_values in
  Term.App
    ( Term.App
        (Term.Def (Values.need e token "AGDATCM"), Term.Def Term.level_zero),
      Term.Def (Values.need e token "UNIT") )

(* Agda's [unquoteDecl x₁ … xₙ = m] and [unquoteDef x₁ … xₙ = m]. In [m],
   checked in compile-time mode against [TC ⊤], each [xᵢ] stands for its
   [Name]. [unquoteDecl] makes the names, which [m] must declare and define;
   [unquoteDef] takes the functions whose signatures are waiting for their
   clauses, which [m] must define. [m] runs in the context of the
   declaration, and every definition it generates is checked as a written
   one is. *)
let declarations ?before_final_clauses e ctx token (kind : Parse.unquote) names
    value =
  let module Declarations = Reflection_declarations in
  let module Values = Reflection_values in
  let generation = Declarations.new_generation ~tactic:false in
  let ids =
    List.map
      (fun name_token ->
        let spelling = Session.text e name_token in
        match kind with
        | Parse.Unquote_def -> (
            match Definitions.function_of e spelling with
            | Some id
              when match (Term.global e.Session.core id).Term.definition with
                   | Term.Function { Term.tree = None; _ } -> true
                   | _ -> false ->
                Hashtbl.replace generation.definable id ();
                id
            | _ ->
                Session.fail e name_token
                  ("Missing type signatures for unquoteDef " ^ spelling))
        | Parse.Unquote_decl | Parse.Unquote_data ->
            Session.fresh e name_token spelling Session.Definition;
            let id = Declarations.reserve e spelling in
            if e.session.terminating_scope then
              Session.Ids.replace e.session.assumed_terminating id ();
            Hashtbl.replace generation.reserved id (Some name_token);
            generation.scoped <- (id, name_token) :: generation.scoped;
            id)
      names
  in
  generation.told <- List.rev ids;
  (match (kind, ids) with
  | Parse.Unquote_data, data :: constructors ->
      generation.data <- Some (data, constructors)
  | _ -> ());
  let name_type = Term.VDef (Values.need e token "QNAME", []) in
  let inner =
    List.fold_left2
      (fun inner name_token id ->
        let spelling = Session.text e name_token in
        Context.define e.core inner spelling (Term.explicit spelling) name_type
          (Term.VLit (Term.Name (Term.Defined_name id))))
      ctx names ids
  in
  let computation =
    Session.erased_position e true (fun () ->
        Expression.check e inner value (Session.eval e inner (tc_unit e token)))
  in
  let r = { (start e ctx token) with generation = Lazy.from_val generation } in
  let continuation =
    match before_final_clauses with None -> Done | Some use -> Final_local use
  in
  Fun.protect
    ~finally:(fun () -> e.generated <- Session.Generated.of_list [])
    (fun () ->
      (try
         capture_operands e (fun () ->
             ignore
               (Tc_interpreter.run r ctx
                  (Reflection_holes.declaration e inner computation)
                  continuation))
       with
      | Values.Failed message -> Session.fail e token message
      | Values.Commit_after_definition ->
          Session.fail e token Values.commit_error);
      check_generated r generation);
  List.iter
    (fun (id, name_token) ->
      Declarations.bind_name ~at_signature:false e ctx id name_token;
      (* The reflected argument info decides instance visibility even
         inside an instance block. Its declarations are already handled. *)
      if e.instance_block = Some e.nesting then
        e.instance_declared <- id :: e.instance_declared)
    (List.rev generation.scoped)
