(* A case result [?T Γ (f xs) = D] may determine an overloaded
   constructor only after f receives its clauses. A split on a variable
   can leave a neutral call, while a constant body may expose a constructor. *)
let pending_motive ?split (e : Session.state) id =
  let waits head spine =
    match split with
    | None -> head <> id
    | Some slot -> (
        head = id
        &&
        let n = List.length spine in
        Term.charge e.core n;
        slot >= 0 && slot < n
        &&
        match List.nth spine (n - 1 - slot) with
        | Term.EApp argument -> (
            match Eval.force e.core (Eval.force_operand e.core argument) with
            | Term.VRigid (_, []) -> true
            | _ -> false)
        | _ -> false)
  in
  let awaits meta (choice : Session.constructor_obligation) =
    Term.tick e.core;
    match choice.constructor_candidates with
    | _ :: _ :: _ -> (
        match Eval.force e.core choice.constructor_type with
        | Term.VFlex (other, _) -> Option.is_none split && meta = other
        | Term.VPi (binder, _, result)
          when binder.visibility = Term.Explicit
               && (not (binder.erased || binder.irrelevant))
               && e.core.operand_capture = None
               && not (Eval.rewriting_active e.core) -> (
            (* A partial constructor passed to dependent application has
               type [(x : A) → ?T Γ x]. Only its own freshly bound argument
               can expose that same pending family. *)
            let level = choice.constructor_ctx.level in
            let point = Term.VRigid (level, []) in
            match Eval.force e.core (Eval.instantiate e.core result point) with
            | Term.VFlex (other, Term.EApp arg :: _) when meta = other -> (
                match Eval.force e.core (Eval.force_operand e.core arg) with
                | Term.VRigid (slot, []) -> slot = level
                | _ -> false)
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  let blocked left right =
    match (Eval.force e.core left, Eval.force e.core right) with
    | Term.VFlex (meta, Term.EApp index :: _), Term.VDef (data, _)
      when data >= 0 && Option.is_some (Session.datatype_of e data) -> (
        match Eval.force e.core (Eval.force_operand e.core index) with
        | Term.VBlocked (head, (Term.EApp _ :: _ as spine), blocker) ->
            head >= 0
            && blocker = Term.undefined head
            && Session.is_pending e head && waits head spine
            && List.exists (awaits meta) e.constructor_obligations
        | _ -> false)
    | _ -> false
  in
  e.constructor_obligations <> []
  && e.pending <> []
  && List.exists
       (fun (eq : Term.postponed) ->
         Term.tick e.core;
         (not eq.guarded)
         && (blocked eq.left eq.right || blocked eq.right eq.left))
       (Term.postponed e.core)

(* In monomorphic modules an inferred universe level cannot depend on any
   local variable. Ordinary term metavariables keep their scope. *)
let fresh_universe_level e ctx =
  let level =
    if Options.universe_polymorphism e.Session.options then
      Session.eval e ctx (Session.fresh_meta e ctx)
    else Term.VFlex (Term.fresh_meta e.core, [])
  in
  (match level with
  | Term.VFlex (id, arguments) when Options.cumulativity e.options ->
      Term.mark_default_level e.core id (List.length arguments)
  | _ -> ());
  level

(* A type pruned to the outer context may have been checked under a
   hidden binder as well. Match its universe with the outer assignment
   before both levels become independent generalized arguments. *)
let link_outer_sort (e : Session.state) (ctx : Session.ctx) token meta args
    type_ =
  match Eval.force e.core type_ with
  | Term.VSort (Term.VUniverse _) as sort
    when (not (Options.cumulativity e.options))
         && Rename.full_context ctx.level (Eval.observed_spine e.core args) ->
      List.iter
        (fun (o : Session.obligation) ->
          Term.tick e.core;
          if o.obligation_ctx.level = ctx.level then
            match Eval.force e.core o.obligation_meta with
            | Term.VFlex (h, spine)
              when h = meta
                   && Rename.full_context ctx.level
                        (Eval.observed_spine e.core spine) -> (
                match Eval.force e.core o.obligation_type with
                | Term.VSort (Term.VUniverse _) as outer ->
                    Session.unify e ctx token sort outer
                | _ -> ())
            | _ -> ())
        e.obligations
  | _ -> ()

(* A metavariable inserted for an argument of a known type. Once it is solved,
   the type of its solution must agree with that type; this is what determines
   universe levels such as the [a] in [{A : Set a}]. *)
let expect_meta_type ?(binder = false) ?(unused_domain_sort = false) e ctx token
    meta type_ =
  let mode =
    if e.Session.compile_time > 0 then Session.Compile_time
    else if Options.erasure e.options then Session.Run_time_with_erasure
    else Session.Run_time
  in
  e.obligations <-
    {
      Session.obligation_ctx = ctx;
      Session.obligation_meta = meta;
      Session.obligation_type = type_;
      Session.obligation_token = token;
      Session.obligation_mode = mode;
      Session.obligation_irrelevant = e.erasing > 0;
      Session.obligation_binder = binder;
      Session.obligation_unused_sort = unused_domain_sort;
    }
    :: e.obligations;
  Sizes.bounded_meta e ctx token meta type_

(* A typed hole has a quantity obligation. Keep erased locals in
   scope so the solution can pass them to erased arguments. *)
let fresh_argument e ctx =
  if Options.erasure e.Session.options then Context.fresh_meta e.core ctx
  else Session.fresh_meta e ctx

let typed_meta ?unused_domain_sort e ctx token type_ =
  let term =
    if Option.is_some e.Session.generalizing then fresh_argument e ctx
    else
      let scope =
        if e.compile_time > 0 || Options.erasure e.options then ctx
        else Context.without_erased ctx
      in
      Context.fresh_typed_meta e.core scope
  in
  let meta = Session.eval e ctx term in
  (if Options.cumulativity e.options then
     match (meta, Eval.force e.core type_) with
     | Term.VFlex (id, spine), Term.VDef (level, [])
       when level = Term.level_type ->
         Term.mark_default_level e.core id (List.length spine)
     | _ -> ());
  expect_meta_type ?unused_domain_sort e ctx token meta type_;
  term

include Metas_erasure

(* A later constructor or record field can still constrain a header. *)
let rec has_open_meta (e : Session.state) first limit =
  first < limit
  &&
  (Term.tick e.core;
   if Term.meta_solved e.core first || Term.meta_frozen e.core first then
     has_open_meta e (first + 1) limit
   else true)

let projected (e : Session.state) meta =
  List.exists
    (fun (equation : Term.postponed) ->
      Term.tick e.core;
      let projects value =
        match Eval.force e.core value with
        | Term.VFlex (found, spine) ->
            Int.equal found meta
            && List.exists
                 (function Term.EProj _ -> true | Term.EApp _ -> false)
                 spine
        | _ -> false
      in
      projects equation.left || projects equation.right)
    (Term.postponed e.core)

(* Clause inversion can put an untyped function metavariable beneath
   several data constructors. Its first projection can appear on a
   later equation retry. Bound the search on shared values. *)
let untyped_field (e : Session.state) covered value =
  Term.postponed e.core <> []
  &&
  let remaining = ref 32 in
  let rec visit value =
    decr remaining;
    Term.tick e.core;
    match Eval.force e.core value with
    | Term.VFlex (meta, spine) ->
        (not (Hashtbl.mem covered meta))
        && List.for_all
             (function Term.EApp _ -> true | Term.EProj _ -> false)
             spine
    | Term.VCon (_, fields) -> scan fields
    | _ -> false
  and scan = function
    | [] -> false
    | field :: rest ->
        !remaining > 0 && (visit (Eval.force_operand e.core field) || scan rest)
  in
  visit value

(* A data constructor has no type to recover through Session.type_of,
   even after its fields are solved. Field obligations for projected
   metas are collected separately. Leave erasure and the final check
   of every open metavariable to their independent passes. *)
let may_refine_solution e = function
  | Term.VCon (id, _)
    when e.Session.core.operand_capture = None
         && not (Eval.rewriting_active e.core) -> (
      let constructor = Session.constructor_of e id in
      match Session.datatype_of e constructor.Term.datatype with
      | Some { Term.record = false; defined = true; _ } -> false
      | _ -> true)
  | _ -> true

(* A local map can return a function into a family which is still
   waiting for its argument. The earlier family obligation already
   supplies the codomain sort. Compare both applications under the
   same fresh variable before using the ordinary function sort rule. *)
let family_level e ctx solution level family signature =
  let st = e.Session.core and n = ctx.Context.level in
  match (Eval.force st solution, Eval.force st signature) with
  | Term.VPi (binder, domain, body), Term.VPi (parameter, input, range)
    when binder.visibility = Term.Explicit
         && parameter.visibility = Term.Explicit
         && (not
               (binder.erased || binder.irrelevant || parameter.erased
              || parameter.irrelevant))
         && Unify.convertible st n domain input -> (
      let x = Term.VRigid (n, []) in
      match
        ( Eval.force st (Eval.instantiate st range x),
          Session.type_of e ctx domain )
      with
      | ( Term.VSort (Term.VUniverse _ as codomain),
          Some (Term.VSort (Term.VUniverse _ as domain)) )
        when Unify.convertible st (n + 1)
               (Eval.instantiate st body x)
               (Eval.apply st family x) -> (
          match Unify.pi_sort st n domain codomain with
          | Term.VUniverse known -> Unify.try_equate st n level known
          | _ -> false)
      | _ -> false)
  | _ -> false

let function_clause e ctx blocker family =
  Metas_function_clause.infer
    ~expect:(fun token meta type_ -> expect_meta_type e ctx token meta type_)
    e ctx blocker family

(* Pruning replaces a metavariable with one that uses fewer variables.
   Its type can become known later. Limit the candidate record before
   inspecting the types of any fields in the smaller context. *)
let pruned_record e original found type_ ~max_fields =
  Term.meta_birth e.Session.core found = original
  && (not (Session.Ids.mem e.session.kept_types original))
  &&
  match Eval.force e.core type_ with
  | Term.VDef (data, _) -> (
      match Session.datatype_of e data with
      | Some
          {
            Term.record = true;
            Term.defined = true;
            Term.eta = true;
            Term.constructors = [| id |];
            _;
          } ->
          (Session.constructor_of e id).Term.fields <= max_fields
      | _ -> false)
  | _ -> false

let pruned_unit e original found type_ =
  pruned_record e original found type_ ~max_fields:0

(* Only the original all-application spine can use the closed inhabitant
   of a unit or its wrapper without inverting a captured pair. *)
let solve_unit (e : Session.state) meta (info : Term.datatype)
    (o : Session.obligation) =
  let st = e.core in
  let rec arguments n captured = function
    | Term.EApp { Term.operand_raw = Term.VCon (id, [ _; _ ]) } :: rest ->
        Term.tick st;
        let data = (Term.constructor_info st id).Term.datatype in
        arguments (n + 1) (captured || Term.eta_record st data) rest
    | Term.EApp _ :: rest ->
        Term.tick st;
        arguments (n + 1) captured rest
    | [] when captured -> (
        match
          Unify.singleton_term st o.obligation_ctx.level o.obligation_type
        with
        | Some ((Term.Con _ | Term.App (Term.Con _, Term.Con _)) as body) ->
            Unify.install st meta n body
        | _ -> false)
    | _ -> false
  in
  match o.obligation_meta with
  | Term.VFlex (id, spine)
    when id = meta
         && Array.length info.projections <= 1
         && (not (Term.meta_solved st meta))
         && st.operand_capture = None
         && (not st.scope.reading_line)
         && not (Eval.rewriting_active st) ->
      arguments 0 false spine
  | _ -> false

(* Pruning under a lambda can leave its body as a fresh hole with
   the original birth. A fieldless eta record and a wrapper of one
   both have closed constructor terms. Do not synthesize erased
   placeholders or introduce field obligations in the smaller scope. *)
let solve_pruned_body e ctx original found value expected =
  original >= 0 && original <> found
  && (not (Term.meta_frozen e.Session.core found))
  && pruned_record e original found expected ~max_fields:1
  &&
  match Unify.singleton_term e.core ctx.Context.level expected with
  | Some ((Term.Con _ | Term.App (Term.Con _, Term.Con _)) as term) ->
      Unify.try_equate e.core ctx.level value (Session.eval e ctx term)
  | _ -> false

(* A solved value may still contain unsolved metas. Generalizable
   variables kept by the session do not delay the obligation. *)
let solution_has_meta e level solution =
  if e.Session.core.operand_capture = None && not (Eval.rewriting_active e.core)
  then
    Eval.readback_has_meta e.core level
      (fun id -> not (Session.Ids.mem e.session.kept_types id))
      solution
  else Session.term_has_meta e (Eval.quote e.core level solution)

(* A parent record can return while a different field is still pending.
   Reuse an expensive completed comparison only at the very same field
   of the same obligation in this settlement. Assigning more metas
   preserves the equation. Retraction invalidates the witness. *)
let field_checks (st : Term.t) check =
  let recent = ref [] in
  let next = ref 0 in
  fun obligation path value expected ->
    let eligible =
      path > 0 && st.faces.path >= 0
      && st.call_inference = Term.Lossy
      && st.operand_capture = None
      && (not (Eval.rewriting_active st))
      && match expected with Term.VPi _ -> true | _ -> false
    in
    let epoch = st.retractions in
    if
      eligible
      && List.exists
           (fun (who, key, stamp) ->
             who == obligation && key = path && stamp = epoch)
           !recent
    then Term.tick st
    else
      let before = st.fuel and solved = st.solved and pending = st.postponed in
      if
        check obligation value expected
        && eligible
        && before - st.fuel >= 16384
        && solved = st.solved && pending == st.postponed
        && epoch = st.retractions
      then (
        if !next = 16 then (
          recent := [];
          next := 0);
        incr next;
        recent := (obligation, path, epoch) :: !recent)

(* Encode a bounded sequence of nonzero indices. Overflow disables reuse. *)
let field_path path index =
  if path = 0 || path > max_int lsr 6 || index >= 63 then 0
  else (path lsl 6) lor (index + 1)

(* A bounded probe keeps the parent for another pass at the limit.
   In an ordinary opaque block, finish the scan while the definitions
   named by its unfolding clause are still visible. *)
let retry_readback (core : Term.t) ~block pending level solution =
  (* Inspect retained calls without forcing their inferred arguments. *)
  let rec local_field left = function
    | _ when left = 0 -> false
    | [] -> false
    | { Term.operand_raw = Term.VLam _ | Term.VCon (_, _ :: _) } :: _ -> true
    | {
        Term.operand_raw =
          Term.VCall
            ( _,
              Term.EApp
                { Term.operand_raw = Term.VRigid (_, []) | Term.VFlex _ }
              :: _,
              Term.VCon (_, _ :: _) );
      }
      :: _ ->
        true
    | { Term.operand_raw = Term.VCall (_, _, Term.VDef (head, _)) } :: _
      when head >= 0
           &&
           match (Term.global core head).definition with
           | Term.Function _ -> true
           | _ -> false ->
        true
    | { Term.operand_raw = Term.VCall (id, _, _) } :: _
      when id >= core.scope.completed_globals ->
        true
    | _ :: rest -> local_field (left - 1) rest
  in
  let bounded =
    match solution with
    | Term.VCon (_, fields) when core.call_inference = Term.Lossy ->
        if core.faces.path < 0 then block < 0 else local_field 16 fields
    (* Local equivalences can expose two applied maps in a pair. Retain
       the parent on uncertainty, as for a lossy record. *)
    | Term.VCon
        ( _,
          [
            { Term.operand_raw = Term.VCall (_, _ :: _, Term.VRigid _) };
            { Term.operand_raw = Term.VCall (_, _ :: _, Term.VDef _) };
          ] ) ->
        core.call_inference = Term.Unique
        && core.faces.path < 0 && block < 0 && core.retain_calls
        && (not core.scope.reading_line)
        && not core.scope.reading_endpoint
    | _ -> false
  in
  if bounded then
    let query = Eval.Readback.Pending pending in
    let remaining = ref 1024 in
    let rec visit level value =
      if !remaining = 0 then true
      else (
        decr remaining;
        if !remaining land 63 = 0 then Term.tick core;
        Eval.readback_occurs core query visit level value)
    in
    visit level solution
  else Eval.readback_has_meta core level pending solution

let retry_solution e level solution =
  let core = e.Session.core in
  if core.operand_capture <> None || Eval.rewriting_active core then
    solution_has_meta e level solution
  else
    let pending id = not (Session.Ids.mem e.session.kept_types id) in
    let block = e.unfolding.block in
    (not (Metas_dependencies.closed_record core ~block pending solution))
    && retry_readback core ~block pending level solution

(* A large solution can cost more to read back than the whole store.
   Once settlement has spent that much work, check the store instead.
   A positive answer certifies absence only within this settlement.
   Appending a meta or rolling back a solution ends the certificate. *)
let[@inline always] closed_store (core : Term.t) kept =
  let since = ref (Term.remaining_steps core) in
  let count = ref (-1) and epoch = ref (-1) in
  fun () ->
    let n = Term.meta_count core in
    if !count = n && !epoch = core.retractions then true
    else if
      core.faces.path < 0 || !since - Term.remaining_steps core < max 65536 n
    then false
    else
      let rec scan i =
        if i < 0 then true
        else (
          if i land 63 = 0 then Term.tick core;
          (Term.meta_solved core i || kept i) && scan (i - 1))
      in
      let closed = scan (n - 1) in
      since := Term.remaining_steps core;
      if closed then (
        count := n;
        epoch := core.retractions);
      closed

(* The coverage index needs only exposed metavariables. A constructor,
   a lambda or a function still waiting for an argument cannot expose
   one. Follow only straight-line binders. The obligation pass in settlement
   still forces and checks each solution in its current context. *)
let rigid_solution (core : Term.t) id spine =
  let rec arguments fuel count = function
    | _ when fuel = 0 -> false
    | [] -> solved fuel count id
    | Term.EApp _ :: rest -> arguments (fuel - 1) (count + 1) rest
    | Term.EProj _ :: _ -> false
  and solved fuel count meta =
    match core.metas.(meta).Term.solution with
    | Some (Term.VLam (_, body)) ->
        count = 0 || head (fuel - 1) (count - 1) body.body
    | _ -> false
  and head fuel count = function
    | _ when fuel = 0 -> false
    | Term.App (fn, _) -> head (fuel - 1) (count + 1) fn
    | Term.Lam (_, body) -> count = 0 || head (fuel - 1) (count - 1) body
    | Term.Con _ -> true
    | Term.Meta meta -> solved fuel count meta
    | Term.Def fn when fn >= 0 -> (
        match (Term.global core fn).definition with
        | Term.Function { tree = Some tree; constant = None; builtin = None } ->
            clause (fuel - 1) count tree
        | _ -> false)
    | _ -> false
  and clause fuel count = function
    | _ when fuel = 0 -> false
    | Term.Bind tree -> count = 0 || clause (fuel - 1) (count - 1) tree
    | Term.Body body -> head (fuel - 1) count body
    | _ -> false
  in
  arguments 64 0 spine

let unsolved_argument e token =
  Session.fail e token
    "unsolved metavariable: this implicit argument cannot be inferred"

(* A helper in a signature can expand an earlier implicit record into
   fresh field metavariables. Like a nested definition, it checks its own
   holes while the enclosing declaration checks the inherited ones. *)
let unsolved e first limit =
  let inherited meta =
    let birth = Term.meta_birth e.Session.core meta in
    birth < first
    && (e.nesting > 0
       ||
       match e.generalizing with
       | Some scope -> birth >= scope.mark
       | None -> false)
  in
  for meta = first to limit - 1 do
    if
      not
        (Term.meta_solved e.Session.core meta
        || Term.meta_frozen e.core meta
        || (match e.cumulative_mutual with
           | Some start ->
               Term.meta_birth e.core meta >= start
               && Unify.default_level_arity e.core meta >= 0
           | None -> false)
        || inherited meta)
    then unsolved_argument e (Term.meta_origin e.core meta)
  done

let check_solution_erasure e obligation solution =
  let ctx = obligation.Session.obligation_ctx in
  let position = if obligation.obligation_irrelevant then Weak else Strong in
  try
    solution_erasure ~index:false e ctx position obligation.obligation_type
      solution
  with
  | Erased_variable -> unsolved_argument e obligation.obligation_token
  | Erased_head ->
      Session.fail e obligation.obligation_token
        (Printf.sprintf
           "[MetaErasedSolution] Cannot instantiate a run-time metavariable to \
            %s because the solution uses an erased definition"
           (Session.show e ctx solution))

let finish_solution_erasure e obligation =
  let solution = obligation.Session.obligation_meta in
  match check_solution_erasure e obligation solution with
  | Usable -> ()
  | Waiting ->
      Session.fail e obligation.obligation_token
        "cannot determine the erasure of this metavariable solution"
  | Erasure_constraint ->
      let message =
        if obligation.obligation_irrelevant then
          "unsolved metavariable: the solution uses an erased definition"
        else
          Printf.sprintf
            "[UnsolvedConstraints] Cannot solve erasure constraint: the \
             solution %s uses an erased definition"
            (Session.show e obligation.obligation_ctx solution)
      in
      Session.fail e obligation.obligation_token message

(* Agda's [scopeCheckTactic]: a tactic on an explicit or instance binder is
   ignored with a warning. *)
let hidden_tactic e visibility tactic =
  match tactic with
  | Some (tactic : Parse.expr) when visibility <> Term.Implicit ->
      Session.warn e tactic.first Warnings.UselessTactic
        "Ignoring `tactic' attribute for non-hidden (explicit or instance) \
         binder";
      None
  | tactic -> tactic

(* agx runs tactics on relevant arguments only. *)
let refuse_tactic_binder e token (binder : Term.binder) =
  if Option.is_some binder.tactic && binder.irrelevant then
    Session.unsupported e token "a tactic on an irrelevant argument"

(* An omitted hidden argument: a metavariable of its type. When the binder
   has a tactic, Agda's [implicitNamedArgs] runs it on the metavariable at
   once, under the argument's modality. Only a relevant hidden binder keeps
   a tactic. *)
let omitted_with_result ~expected e ctx token (binder : Term.binder)
    (closure : Term.closure) type_ =
  Session.erased_position e binder.erased (fun () ->
      let meta = typed_meta e ctx token type_ in
      (match binder.tactic with
      | None -> ()
      | Some tactic ->
          let result =
            match expected with Null -> None | This ty -> Some (closure, ty)
          in
          e.Session.hooks.run_tactic ~result e ctx token
            (Eval.eval e.core closure.Term.env tactic)
            meta type_);
      meta)

let omitted_meta e ctx token binder closure type_ =
  omitted_with_result ~expected:Null e ctx token binder closure type_

(* An omitted hidden irrelevant argument, or an omitted irrelevant field: as
   upstream, a metavariable that must be solved, so evidence is required
   even though its value is erased. Conversion can solve it from erased
   evidence that it meets. *)
let irrelevant_meta e ctx token ~erased type_ =
  let id = Term.meta_count e.Session.core in
  e.erasing <- e.erasing + 1;
  let meta =
    Session.erased_position e erased (fun () -> typed_meta e ctx token type_)
  in
  e.erasing <- e.erasing - 1;
  Term.mark_irrelevant_goal e.core id;
  Term.App (Term.Def Term.erased, meta)

(* A family argument of type [A → Set ℓ] can be solved to
   [λ x → ?B Γ x]. The obligation supplies the type of the entire
   family only when the application preserves every slot in order. *)
let eta_family_type (e : Session.state) (ctx : Session.ctx)
    (o : Session.obligation) meta body =
  let st = e.core in
  let n = ctx.level in
  Term.tick st;
  match o.obligation_meta with
  | Term.VFlex (_, args)
    when o.obligation_ctx.bound == ctx.bound
         && (not o.obligation_irrelevant)
         && Rename.full_context n (Eval.observed_spine st args)
         && not (Eval.rewriting_active st) -> (
      match Eval.force st o.obligation_type with
      | Term.VPi (binder, _, result)
        when binder.visibility = Term.Explicit
             && not (binder.erased || binder.irrelevant) -> (
          let x = Term.VRigid (n, []) in
          match Eval.force st (Eval.instantiate st body x) with
          | Term.VFlex (h, spine)
            when h = meta
                 && Rename.full_context (n + 1) (Eval.observed_spine st spine)
            -> (
              match Eval.force st (Eval.instantiate st result x) with
              | Term.VSort (Term.VUniverse _) -> Some (n, o.obligation_type)
              | _ -> None)
          | _ -> None)
      | _ -> None)
  | _ -> None
