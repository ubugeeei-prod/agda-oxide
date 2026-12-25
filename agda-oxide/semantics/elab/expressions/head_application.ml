include Head_plan
module Build = Head_build
module Motives = Equality_motives
module Order = Head_order
module Records = Head_records
module Targets = Head_targets
module InstanceOrder = Head_instances
module Operands = Head_operands
module Elimination = Head_elimination

(* Facts about one application that hold for every step of its plan. *)
type planner = {
  application : Build.application;
  depends : Term.closure -> bool;
      (** Whether the rest of the type depends on the argument. *)
  function_result : bool;
  map_before_proof : bool;
  first_meta : int;
}

(* What remains to be planned. [term] of type [type_] takes [operands],
   recorded latest first, and then [arguments]. *)
type plan = {
  term : Term.term;
  type_ : Term.value;
  arguments : Operators.argument list;
  operands : operand list;
  applied_family : bool;  (** A dependent argument is already part of [term]. *)
  defer_functions : bool;
}

let unrestricted (binder : Term.binder) =
  not (binder.irrelevant || binder.erased)

let explicit (binder : Term.binder) = binder.visibility = Term.Explicit

(* An explicit argument without a name. *)
let positional (argument : Operators.argument) =
  argument.arg_visibility = Term.Explicit && argument.arg_name = None

(* A positional argument written as one term. *)
let bare (argument : Operators.argument) =
  positional argument && argument.arg_binders = []
  && argument.arg_checker = None

(* The hidden binders of a function type precede its explicit argument. *)
let hides_binder = function
  | [] | { Operators.arg_visibility = Term.Explicit; _ } :: _ -> true
  | _ -> false

(* Whether an occurrence of the argument remains in the rest of the type. One
   among the arguments of a metavariable may be gone once it is solved, as
   the level of a datatype in the result is; then the value decides. *)
let dependence (e : Session.state) (ctx : Context.t) type_ arguments =
  let uses = Term.telescope_uses type_ arguments in
  fun (closure : Term.closure) ->
    let semantic () = Order.depends_on_input e.core ctx.level closure in
    match Term.indexed_occurrence uses closure.body with
    | Term.Absent -> false
    | Term.Rigid_use -> true
    | Term.Under_meta -> semantic ()
    | Term.Unindexed ->
        Term.free_in 0 closure.body
        && (Term.free_rigidly 0 closure.body || semantic ())

(* In [subst (λ p → ...) q], the path [q] can determine whether
   [p i] is interval application. Its domain is independent of
   the family. Check it first, but apply in source order. *)
let path_before_family { application; _ } binder domain (closure : Term.closure)
    family proof =
  let { Build.state = e; ctx; expected; _ } = application in
  match closure.body with
  | Term.Pi (next, input, _) ->
      explicit binder && explicit next && unrestricted binder
      && unrestricted next && positional family && positional proof
      && Order.operand proof
      && (not (Order.has_lambda proof))
      && (Options.cubical e.options <> `None
          && Order.path_map e ctx family
          && Operands.unknown_domain e ctx.level domain
          && (not
                (Head_macros.macro_operand e ctx proof
                && Option.is_some (Session.path_type e expected)))
          && Motives.independent_path e ctx binder domain closure input
         || Options.cubical e.options = `None
            && Records.family_map e ctx family binder domain closure input)
  | _ -> false

(* A named producer, including a partial application, can fix the
   relation before a consumer's hidden binders specialize it.
   Only a bare local can supply the unrelated waiting case. *)
let named_producer { application; _ } plan (binder : Term.binder) domain
    argument =
  let { Build.state = e; ctx; expected; _ } = application in
  let waits = function
    | Waiting _ as operand -> Operands.waits e ctx expected operand
    | _ -> false
  in
  explicit binder && (not binder.irrelevant) && bare argument
  &&
  match argument.arg_tree with
  | ( Mixfix.Leaf { form = Parse.Ident; _ }
    | Mixfix.Apply (Mixfix.Leaf { form = Parse.Ident; _ }, _) ) as tree -> (
      ((not binder.erased) && Order.supplies_relation e ctx plan.operands domain)
      ||
      match tree with
      | Mixfix.Leaf { first; last; _ } when first = last ->
          List.exists waits plan.operands
          && Context.lookup ctx (Session.text e first) >= 0
      | _ -> false)
  | _ -> false

(* The argument fixes the types of the ones after it. *)
let supplies_later { application; map_before_proof; _ } binder domain closure
    (argument : Operators.argument) rest =
  let { Build.state = e; ctx; expected; _ } = application in
  explicit binder && unrestricted binder && positional argument
  && argument.arg_checker = None
  && Order.operand argument
  && (not (Operands.clausal_operand argument.arg_tree))
  && (map_before_proof
     || Head_macros.maps_macro e ctx domain expected rest
     || Records.inverse_map e expected domain closure rest
     || Records.indexed_path_record e expected closure rest
     || Targets.endpoint_proof e expected closure rest
     || Order.indexed_lambda e closure argument rest
     || Targets.mapped_endpoints e ctx expected argument domain closure rest)

(* The application needs more than the written order to check the argument. *)
let open_domain { application; _ } (binder : Term.binder) domain closure
    (argument : Operators.argument) rest =
  let { Build.state = e; ctx; expected; _ } = application in
  explicit binder && (not binder.irrelevant) && bare argument
  && (Records.relation_clauses e ctx domain argument rest
     || Head_macros.path_macro e ctx domain argument
     || Operands.returns_clauses e argument.arg_tree
        && Operands.unknown_domain e ctx.level domain
     || Operands.unknown_result e ~through_explicit:false ctx.level domain
     || ((not binder.erased) && Motives.congruence e expected closure rest)
     || List.exists Order.has_lambda rest
        && Operands.unknown_result e ~through_explicit:true ctx.level domain)

(* A family or an index that later operands are typed by. *)
let family_first { application; function_result; _ } (binder : Term.binder)
    domain closure argument rest =
  let { Build.state = e; ctx; chain; _ } = application in
  explicit binder && positional argument && (not binder.irrelevant)
  && Order.operand argument
  && ((function_result || chain)
      && (Order.returns_type e ctx.level domain
         || Order.index_before_family e function_result argument closure)
     || Head_macros.before_macro e ctx domain rest)

(* A written argument whose index can determine an instance, before an
   argument whose clauses need the result. *)
let index_before_clauses { application; _ } binder (closure : Term.closure)
    (argument : Operators.argument) next rest =
  let e = application.Build.state in
  let implicit = binder.Term.visibility = Term.Implicit in
  (match argument.arg_visibility with
  | Term.Implicit -> implicit
  | Term.Explicit -> (
      explicit binder && argument.arg_name = None
      &&
      match closure.body with
      | Term.Pi ({ visibility = Term.Instance; _ }, _, _) -> true
      | _ -> false)
  | Term.Instance -> false)
  && (Order.has_clauses next
     || Operands.returns_clauses e next.arg_tree
     ||
     match rest with
     | [
      {
        Operators.arg_visibility = Term.Explicit;
        arg_tree = Mixfix.Leaf atom;
        arg_checker = None;
        _;
      };
     ] ->
         implicit && Operands.applied_lambda atom
     | _ -> false)

let instantiate { application = { Build.state = e; ctx; _ }; _ } closure term =
  Eval.instantiate e.core closure (Session.eval e ctx term)

(* Record an operand and continue with the arguments after it. *)
let record plan operand ~result ~rest =
  {
    plan with
    type_ = result;
    arguments = rest;
    operands = operand :: plan.operands;
  }

let check_next planner plan domain closure argument rest =
  let argument = Build.check planner.application argument domain in
  let result = instantiate planner closure argument in
  record plan (Ready argument) ~result ~rest

(* Insert omitted binders and apply the next arguments as written. *)
let apply_next { application; _ } plan arguments rest =
  let term = Build.build application plan.term plan.operands in
  let term, type_ = Build.apply application term plan.type_ arguments in
  { plan with term; type_; arguments = rest; operands = [] }

let in_order { application; _ } { term; operands; type_; arguments; _ } =
  Build.in_order application term operands type_ arguments

(* See [path_before_family]. *)
let check_path_first { application; _ } plan domain (closure : Term.closure)
    input family proof rest =
  let { Build.state = e; ctx; _ } = application in
  let input =
    Eval.eval e.core
      ({ Term.operand_raw = Term.VDef (Term.erased, []) } :: closure.env)
      input
  in
  let path = Build.check application proof input in
  (* Inferring the path through a square can leave equations waiting
     on its faces. Retry them before classifying the motive's binder. *)
  if Term.postponed e.core <> [] && Operands.unknown_domain e ctx.level domain
  then Metas.finish_declaration ~defer:true e (Term.meta_count e.core);
  (* The path can fix the carrier of a constructor in the motive.
     Check its universe before introducing the motive's binder. *)
  if e.obligations <> [] && Order.returns_type e ctx.level domain then
    Metas.settle e;
  let motive = Build.check application family domain in
  let next = Eval.instantiate e.core closure (Session.eval e ctx motive) in
  let result = Session.instantiate_pi e next (Session.eval e ctx path) in
  {
    plan with
    type_ = result;
    arguments = rest;
    operands = Ready path :: Ready motive :: plan.operands;
  }

(* In [apply f (build λ where …)] or [apply sym (join p prove)],
   [B x] may cease to depend on [x] once [f] fixes [B]. Let the
   target fix its endpoints before checking the lambda or running
   the proof macro. Still check the entire application. *)
let check_target_first { application; _ } plan ~index env =
  let { Build.state = e; ctx; expected; _ } = application in
  let term = Build.build application plan.term plan.operands in
  (match Eval.force e.core (Eval.eval e.core env (Term.Var (index - 1))) with
  | Term.VLam (_, family)
    when Term.term_reads (ref 256) 0 family.body land 1 = 0 ->
      let result =
        Eval.instantiate e.core family (Term.VDef (Term.erased, []))
      in
      ignore (Unify.try_equate e.core ctx.level result expected)
  | _ -> ());
  Build.in_order application term [] plan.type_ plan.arguments

(* See [Targets.equal_records]. *)
let check_records_first planner plan domain ~index env argument =
  let { application; _ } = planner in
  let { Build.state = e; ctx; expected; _ } = application in
  let term = Build.build application plan.term plan.operands in
  let family = Eval.eval e.core env (Term.Var (index - 1)) in
  if Targets.equal_records e ctx family expected then
    Term.App (term, Build.check application argument domain)
  else in_order planner { plan with term; operands = [] }

(* Compare the result type once every argument has an operand. *)
let check_result { application; first_meta; _ } plan forced =
  let { Build.state = e; ctx; token; expected; _ } = application in
  let { term; operands; type_; _ } = plan in
  let is_waiting = function Waiting _ -> true | _ -> false in
  let rigid_domain = function
    | Waiting (_, domain, _) -> (
        match Eval.force e.core domain with
        | Term.VBlocked _ | Term.VFlex _ -> false
        | _ -> true)
    | Constrained _ -> false
    | Ready _ | Erased_instance _ -> true
  in
  match forced with
  | Term.VPi _ | Term.VFlex _ ->
      (* A projection may reveal hidden arguments once its pair is known. *)
      if plan.applied_family then
        Order.constrain_function_domain e ctx token expected forced;
      Build.result_between application term operands type_
  | _ when Option.is_some (Sizes.size_type e expected) ->
      (* A size is compared with a bounded size type by its value, once
         it is built. *)
      let term = Build.build application term operands in
      Sizes.subtype
        ~value:(lazy (Session.eval e ctx term))
        e ctx token forced expected;
      term
  | Term.VBlocked (family, _, blocker)
    when blocker >= 0
         && (Order.supplies_indices e ctx family blocker operands
            || List.exists is_waiting operands
               && List.for_all rigid_domain operands) ->
      (* Agda compares a target early only when it is rigid. A call
         blocked on a metavariable, such as [Sem ?t] in [ev k], can
         unfold to a hidden function type once the operands solve the
         metavariable. Check them first, then insert hidden arguments.
         Compare the result first if an operand needs its type. *)
      Build.in_order application term operands type_ []
  | _ ->
      Metas.settle_call_instances e ~original:type_ forced expected;
      let inferred =
        if List.is_empty operands then
          Elimination.operand_family e term type_ forced expected
        else Elimination.comparison_family e type_ forced
      in
      Metas.prepare_path_endpoints e ~first:first_meta token inferred expected;
      Order.check_result e ctx token term inferred expected;
      Build.build application term operands

(* The rules are tried in the order of the functions below. Every rule but
   the last changes the order in which operands are checked or gives them a
   placeholder. The application always keeps its written order. *)

let rec check_plan planner plan =
  let { Build.state = e; ctx; token; expected; _ } = planner.application in
  let forced = Eval.force e.core plan.type_ in
  Order.path_motive e ctx token expected forced plan.arguments;
  Targets.inverse_target e ctx expected forced plan.arguments;
  check_reordered planner plan forced

(* Rules that look at a family together with its proof, or at the target. *)
and check_reordered planner plan forced =
  let { application; _ } = planner in
  let { Build.state = e; ctx; token; expected; _ } = application in
  match (forced, plan.arguments) with
  | Term.VPi (binder, domain, closure), family :: proof :: rest
    when explicit binder && unrestricted binder && positional family
         && positional proof
         && Motives.equality_motive e ctx expected domain closure family proof
    ->
      let motive, x, y, q, result =
        Motives.transport e ctx token domain closure family proof
          (Build.resolve application)
      in
      check_plan planner
        {
          plan with
          type_ = result;
          arguments = rest;
          operands =
            Ready q :: Ready y :: Ready x :: Ready motive :: plan.operands;
        }
  | ( Term.VPi
        (binder, domain, ({ Term.body = Term.Pi (_, input, _); _ } as closure)),
      family :: proof :: rest )
    when path_before_family planner binder domain closure family proof ->
      check_plan planner
        (check_path_first planner plan domain closure input family proof rest)
  | ( Term.VPi
        (binder, _, { Term.body = Term.App (Term.Var index, Term.Var 0); env }),
      [ argument ] )
    when index > 0 && explicit binder && unrestricted binder && bare argument
         && e.core.operand_capture = None
         && (not (Eval.rewriting_active e.core))
         && Targets.proof e ctx expected plan.operands argument ->
      check_target_first planner plan ~index env
  | Term.VPi (binder, domain, closure), [ argument ]
    when explicit binder && unrestricted binder && bare argument
         && Order.operand argument
         && Records.prioritize_input e ctx plan.operands domain argument ->
      check_plan planner (check_next planner plan domain closure argument [])
  | _ -> check_written planner plan forced

(* Rules for the next written argument. *)
and check_written planner plan forced =
  let { application; map_before_proof; depends; _ } = planner in
  let { Build.state = e; ctx; expected; _ } = application in
  match (forced, plan.arguments) with
  | Term.VPi (binder, domain, closure), argument :: rest
    when Operators.accepts binder argument
         && Order.operand argument
         && not (depends closure) ->
      let result =
        Eval.instantiate e.core closure (Term.VDef (Term.erased, []))
      in
      check_plan planner
        (record plan (Waiting (argument, domain, usage binder)) ~result ~rest)
  | Term.VPi (binder, domain, closure), [ argument ]
    when named_producer planner plan binder domain argument ->
      check_plan planner (check_next planner plan domain closure argument [])
  | Term.VPi (binder, domain, closure), argument :: (_ :: _ as rest)
    when supplies_later planner binder domain closure argument rest ->
      let next = check_next planner plan domain closure argument rest in
      if map_before_proof then Order.path_images e ctx expected next.type_;
      check_plan planner next
  | Term.VPi (binder, domain, closure), argument :: rest
    when open_domain planner binder domain closure argument rest ->
      check_open_domain planner plan binder domain closure argument rest
  | _ -> check_hidden planner plan forced

(* See [open_domain]. In [zip _,_ (λ f g p → …)] the lambda can need its
   result family first. Typed placeholders preserve earlier operands. *)
and check_open_domain planner plan binder domain closure
    ({ arg_tree = tree; _ } as argument) rest =
  let { Build.state = e; ctx; expected; _ } = planner.application in
  let partial = rest = [] in
  (* The result can disambiguate [pad] in [cong pad p]. *)
  let synonym =
    match domain with Term.VPi _ -> not binder.Term.erased | _ -> false
  in
  let overloaded = Order.overloaded e ctx ~bare:partial ~synonym tree in
  let kind = Operands.operand_kind e ctx tree in
  let plan =
    {
      plan with
      defer_functions =
        plan.defer_functions || Order.defer_maps e ctx overloaded kind rest;
    }
  in
  if
    Head_macros.path_macro e ctx domain argument
    || Records.relation_clauses e ctx domain argument rest
    || overloaded || plan.defer_functions
    || (not binder.erased)
       && ((not partial) || planner.function_result)
       && Operands.needs_hidden_domain ~partial e tree domain
  then (
    let origin = Operators.tree_token e tree in
    Term.set_origin e.core origin;
    let meta = Term.meta_count e.core in
    let placeholder =
      let ctx = Context.argument_scope binder ctx in
      Session.erased_position e binder.erased (fun () ->
          Session.eval e ctx (Metas.typed_meta e ctx origin domain))
    in
    let result = Eval.instantiate e.core closure placeholder in
    let operand =
      Constrained
        {
          argument;
          domain;
          placeholder;
          erased = binder.erased;
          flat = binder.flat;
        }
    in
    let next = record plan operand ~result ~rest in
    match kind with
    | `Section ->
        Term.preserve_meta_scope e.core meta (stack_ fun () ->
            check_plan planner next)
        [@nontail]
    | `Clauses | `Other -> check_plan planner next)
  else if (not binder.erased) && Motives.congruence e expected closure rest then
    check_plan planner (check_next planner plan domain closure argument rest)
  else
    match (closure.body, Eval.force e.core expected) with
    | Term.App (Term.Var index, Term.Var 0), Term.VDef (id, _)
      when index > 0 && partial && (not binder.erased) && id = e.core.faces.path
           && e.core.operand_capture = None
           && not (Eval.rewriting_active e.core) ->
        check_records_first planner plan domain ~index closure.env argument
    | _ -> in_order planner plan

(* Rules for the binders that the application omits. *)
and check_hidden planner plan forced =
  let { application; _ } = planner in
  let { Build.state = e; ctx; token; expected; _ } = application in
  let { arguments; _ } = plan in
  match (forced, arguments) with
  | Term.VPi (({ visibility = Term.Implicit; _ } as binder), domain, closure), _
    when hides_binder arguments ->
      Term.set_origin e.core token;
      let meta =
        if binder.irrelevant then
          Metas.irrelevant_meta e ctx token ~erased:binder.erased domain
        else Metas.omitted_meta e ctx token binder closure domain
      in
      let result = instantiate planner closure meta in
      check_plan planner (record plan (Ready meta) ~result ~rest:arguments)
  | ( Term.VPi
        ( ({ visibility = Term.Instance; irrelevant = true; _ } as binder),
          domain,
          closure ),
      _ )
    when hides_binder arguments
         &&
         match arguments with
         | [] -> true
         | argument :: _ ->
             Order.has_clauses argument || Order.absurd_later arguments ->
      let evidence = Instances.irrelevant_evidence e ctx token in
      let result =
        instantiate planner closure (Term.App (Term.Def Term.erased, evidence))
      in
      let operand = Erased_instance { token; binder; domain; evidence } in
      check_plan planner (record plan operand ~result ~rest:arguments)
  | Term.VPi ({ visibility = Term.Instance; _ }, _, _), [ first; proof; last ]
    when InstanceOrder.proof_chain e ctx expected first proof last ->
      check_plan planner (apply_next planner plan [ first ] [ proof; last ])
  | Term.VPi ({ visibility = Term.Instance; _ }, _, _), [ first; last ]
    when InstanceOrder.applied_pattern e ctx expected first last -> (
      let next = apply_next planner plan [ first ] [ last ] in
      match InstanceOrder.tail e ctx next.term next.type_ expected last with
      | Proof (domain, body) ->
          InstanceOrder.apply_proof application.check e ctx token next.term last
            domain body expected
      | Independent (domain, result) ->
          let operand = Waiting (last, domain, Unrestricted) in
          check_plan planner (record next operand ~result ~rest:[])
      | In_order -> in_order planner next)
  | ( Term.VPi
        ( ({ visibility = Term.Instance; irrelevant = false; _ } as binder),
          domain,
          closure ),
      ({ arg_visibility = Term.Explicit; _ } as argument) :: rest )
    when InstanceOrder.continue e ctx expected argument rest ->
      let origin = Operators.tree_token e argument.arg_tree in
      let term = Build.build application plan.term plan.operands in
      let term, type_ =
        Elimination.insert_instance e ctx origin term binder domain closure
      in
      check_plan planner { plan with term; type_; operands = [] }
  | _, [] -> check_result planner plan forced
  | _ -> check_dependent planner plan forced

(* Rules for a dependent argument whose value later types need. *)
and check_dependent planner plan forced =
  let { application; _ } = planner in
  let { Build.state = e; ctx; expected; _ } = application in
  match (forced, plan.arguments) with
  | Term.VPi (binder, domain, closure), argument :: (_ :: _ as rest)
    when family_first planner binder domain closure argument rest ->
      let term = Build.build application plan.term plan.operands in
      let argument =
        Session.erased_position e binder.erased (fun () ->
            Build.check_flat application ~flat:binder.flat argument domain)
      in
      check_plan planner
        {
          plan with
          term = Term.App (term, argument);
          type_ = instantiate planner closure argument;
          arguments = rest;
          operands = [];
          applied_family = true;
        }
  | Term.VPi (binder, domain, closure), argument :: rest
    when Operators.accepts binder argument
         && Order.operand argument
         && (Order.absurd_later rest
            || Motives.equality_indices e expected binder argument rest) ->
      (* A dependent argument is checked in place, so a later proof or
         absurd function can still wait for the result. *)
      check_plan planner (check_next planner plan domain closure argument rest)
  | ( Term.VPi ({ visibility = Term.Explicit; _ }, _, _),
      ({ arg_visibility = Term.Explicit; _ } as index)
      :: ({ arg_visibility = Term.Implicit; _ } as hidden)
      :: (next :: _ as rest) )
    when Operands.returns_clauses e next.arg_tree ->
      (* Consume the dependent index and written carrier before the
         result determines the source of the following map. *)
      check_plan planner (apply_next planner plan [ index; hidden ] rest)
  | Term.VPi (binder, _, closure), argument :: (next :: _ as rest)
    when index_before_clauses planner binder closure argument next rest ->
      (* Insert omitted binders before the written argument. Its index
         can determine an instance and the result can guide the clauses. *)
      check_plan planner (apply_next planner plan [ argument ] rest)
  | Term.VFlex _, _ -> (
      match
        Order.supply_result e ctx plan.type_ plan.operands plan.arguments
          (Build.resolve application)
      with
      | Some (type_, arguments, operands) ->
          check_plan planner { plan with type_; arguments; operands }
      | None -> in_order planner plan)
  | _ -> in_order planner plan

(* Only dependent operands need typed placeholders to wait for the target. *)
let check_application ~check ~apply (e : Session.state) (ctx : Context.t) token
    term type_ (arguments : Operators.argument list) expected =
  let indexed = Records.indexed_macro e ctx arguments in
  let depends = dependence e ctx type_ arguments in
  let map_before_proof = Records.map_before_proof e expected arguments in
  let first_meta = Term.meta_count e.core in
  let function_result =
    match expected with
    | Term.VPi ({ visibility = Term.Explicit; _ }, _, _) -> true
    | _ -> false
  in
  let application =
    {
      Build.state = e;
      ctx;
      token;
      head = term;
      written = arguments;
      expected;
      check;
      apply;
      indexed;
      chain = Build.is_chain e term arguments;
    }
  in
  let planner =
    { application; depends; function_result; map_before_proof; first_meta }
  in
  let plan =
    {
      term;
      type_;
      arguments;
      operands = [];
      applied_family = false;
      defer_functions = false;
    }
  in
  Head_names.prefix_field e
  @@
  match Order.clause_suffix e ~indexed arguments with
  | None -> check_plan planner plan
  | Some (prefix, last) ->
      check_plan planner (apply_next planner plan prefix [ last ])
