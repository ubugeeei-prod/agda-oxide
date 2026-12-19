(* A case result [?T Γ (f xs) = D] may determine an overloaded
   constructor only after f receives its clauses. A split on a variable
   can leave a neutral call, while a constant body may expose a constructor. *)
let pending_motive (e : Session.state) id =
  let awaits meta (choice : Session.constructor_obligation) =
    Term.tick e.core;
    match choice.constructor_candidates with
    | _ :: _ :: _ -> (
        match Eval.force e.core choice.constructor_type with
        | Term.VFlex (other, _) -> meta = other
        | _ -> false)
    | _ -> false
  in
  let blocked left right =
    match (Eval.force e.core left, Eval.force e.core right) with
    | Term.VFlex (meta, Term.EApp index :: _), Term.VDef (data, _)
      when data >= 0 && Option.is_some (Session.datatype_of e data) -> (
        match Eval.force e.core (Eval.force_operand e.core index) with
        | Term.VBlocked (head, Term.EApp _ :: _, blocker) ->
            head >= 0 && head <> id
            && blocker = Term.undefined head
            && Session.is_pending e head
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

let needs_erasure_check obligation =
  obligation.Session.obligation_mode = Session.Run_time_with_erasure

type erasure_position = Strong | Weak | Undetermined
type erasure_check = Usable | Waiting | Erasure_constraint

let weaken = function Strong -> Weak | position -> position

(* Check the quantity of heads in an inferred solution. Explicit arguments
   are checked during elaboration, but inferred arguments can come from
   unification with a type, where erased names can appear freely. *)
exception Erased_head
exception Erased_variable

let solution_erasure ~index (e : Session.state) ctx position expected solution =
  let core = e.core in
  let status = ref Usable in
  let wait () = if !status = Usable then status := Waiting in
  let depth = Term.depth core in
  let name ~position id =
    if Session.Ids.mem e.session.erased id then
      match position with
      | Strong -> raise Erased_head
      | Weak -> status := Erasure_constraint
      | Undetermined -> wait ()
  in
  let rec check ctx ~position expected value =
    Term.tick core;
    Term.enter core;
    (match Eval.force core value with
    | Term.VCall _ | Term.VPending _ | Term.VField_transport _ -> assert false
    | Term.VDef (id, _) when id = Term.erased -> ()
    | Term.VDef (id, spine) ->
        name ~position id;
        let global = Term.global core id in
        let position =
          match global.Term.definition with
          | Term.Datatype _ -> position
          | _ -> weaken position
        in
        check_spine ctx ~position
          (Term.VDef (id, []))
          (Some global.type_value) (List.rev spine)
    | Term.VBlocked (id, spine, blocker) ->
        let position =
          if blocker = Term.rigid then position else Undetermined
        in
        name ~position id;
        check_spine ctx ~position:(weaken position)
          (Term.VBlocked (id, [], blocker))
          (Some (Term.global core id).Term.type_value) (List.rev spine)
    | Term.VCon (id, fields) as constructor -> (
        name ~position id;
        let info = Session.constructor_of e id in
        let signature = (Term.global core id).Term.type_value in
        let check_fields type_ =
          check_spine ctx ~position
            (Term.VCon (id, []))
            type_
            (List.rev_map (fun field -> Term.EApp field) fields)
        in
        if info.Term.parameters = 0 then check_fields (Some signature)
        else
          match Option.map (Eval.force core) expected with
          | Some (Term.VPi (binder, domain, closure))
            when List.compare_length_with fields info.fields < 0 ->
              (* Eta-expand a partial constructor under the expected
                 binder. Its result exposes the parameters needed to
                 check the quantities of the already supplied fields. *)
              let x = Term.VRigid (ctx.Context.level, []) in
              check
                (Session.bind e ctx binder.name binder domain)
                ~position
                (Some (Eval.instantiate core closure x))
                (Eval.apply core constructor x)
          | Some (Term.VDef (data, spine)) when data = info.datatype ->
              check_fields
                (Some
                   (List.fold_left (Session.instantiate_pi e) signature
                      (Context.take info.parameters
                         (Session.arguments_of_spine e spine))))
          | _ -> check_fields None)
    | Term.VRigid (level, spine) ->
        let type_ =
          if level >= 0 && level < ctx.Context.level then (
            if (Context.slot_binder ctx level).Term.erased then
              raise Erased_variable;
            Some (Context.slot_type ctx level))
          else None
        in
        check_spine ctx ~position:(weaken position)
          (Term.VRigid (level, []))
          type_ (List.rev spine)
    | Term.VLam (binder, closure) ->
        let domain, body_type =
          match Option.map (Eval.force core) expected with
          | Some (Term.VPi (_, domain, body)) ->
              ( domain,
                Some (Eval.instantiate core body (Term.VRigid (ctx.level, [])))
              )
          | _ -> (Term.VDef (Term.erased, []), None)
        in
        let body =
          Eval.instantiate core closure (Term.VRigid (ctx.level, []))
        in
        check
          (Session.bind e ctx binder.Term.name binder domain)
          ~position body_type body
    | Term.VPi (binder, domain, closure) ->
        if not binder.Term.erased then
          check ctx
            ~position:(if binder.irrelevant then weaken position else position)
            None domain;
        let body =
          Eval.instantiate core closure (Term.VRigid (ctx.level, []))
        in
        (* The codomain may depend on its own erased input. It remains
           part of the inferred type, so erased names captured from the
           surrounding context must still pass the ordinary checks. *)
        let local =
          if binder.erased then { binder with erased = false } else binder
        in
        check (Session.bind e ctx binder.name local domain) ~position None body
    | Term.VFlex (meta, spine) ->
        (* A run-time hole already has a pending quantity check. Check
           its actual arguments here and leave the solution to that
           original obligation. A compile-time hole has no such guard. *)
        if
          index
          && List.exists
               (fun obligation ->
                 needs_erasure_check obligation
                 &&
                 match obligation.Session.obligation_meta with
                 | Term.VFlex (id, _) -> id = meta
                 | _ -> false)
               e.obligations
        then
          check_spine ctx ~position
            (Term.VFlex (meta, []))
            None (List.rev spine)
        else if not (Term.meta_frozen core meta) then wait ()
    | Term.VSort
        (Term.VUniverse level | Term.VProposition level | Term.VStrict level) ->
        check ctx ~position None level
    | Term.VLevel (_, atoms) ->
        List.iter (fun (atom, _) -> check ctx ~position None atom) atoms
    | Term.VSort _ | Term.VLit _ -> ());
    Term.restore_depth core (Term.depth core - 1)
  and check_spine ctx ~position head type_ = function
    | [] -> ()
    | Term.EApp argument :: rest -> (
        let argument = Eval.force_operand e.core argument in
        Term.tick core;
        match Option.map (Eval.force core) type_ with
        | Some (Term.VPi (binder, domain, codomain)) ->
            if not binder.Term.erased then
              check ctx
                ~position:
                  (if binder.irrelevant then weaken position else position)
                (Some domain) argument;
            if rest <> [] then
              check_spine ctx ~position
                (Eval.apply core head argument)
                (Some (Eval.instantiate core codomain argument))
                rest
        | _ ->
            check ctx ~position:Undetermined None argument;
            check_spine ctx ~position head None rest)
    | (Term.EProj (_, projection) as field) :: rest ->
        Term.tick core;
        name ~position projection;
        if rest <> [] then
          let type_ =
            Option.bind type_ (fun type_ ->
                Session.spine_type e type_ head [ field ])
          in
          check_spine ctx ~position (Eval.apply_elim core head field) type_ rest
  in
  Fun.protect
    ~finally:(fun () -> Term.restore_depth core depth)
    (fun () -> check ctx ~position (Some expected) solution);
  !status

let usable_index_solution ?expected e ctx slot value =
  e.Session.compile_time > 0
  || (not (Options.erasure e.options))
  || (Context.slot_binder ctx slot).Term.erased
  ||
  try
    let type_ =
      match expected with Some t -> t | None -> Context.slot_type ctx slot
    in
    solution_erasure ~index:true e ctx Strong type_ value = Usable
  with Erased_head | Erased_variable -> false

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

(* A further explicit argument asks whether a stuck type family can
   expose a Pi. Use ordinary clause inversion as a probe. Its fresh
   domain can absorb an older unknown, so discard all trial solutions
   and replay only a nullary constructor for the blocking index. *)
let function_clause (e : Session.state) ctx blocker family =
  let st = e.core in
  let rec index = function
    | Term.EApp arg :: rest -> (
        Term.tick st;
        match Eval.force st (Eval.force_operand st arg) with
        | Term.VFlex (id, _) as arg when id = blocker -> Some arg
        | _ -> index rest)
    | _ -> None
  in
  let probe arg =
    let tag = ref None in
    let result =
      Unify.trial ~commit:false st (fun () ->
          let binder = Term.explicit "_" in
          let domain = Session.eval e ctx (Session.fresh_meta e ctx) in
          let body =
            Session.fresh_meta e (Session.bind e ctx "" binder domain)
          in
          let pi = Term.VPi (binder, domain, { Term.env = ctx.env; body }) in
          Unify.equate st ctx.level family pi;
          match (Eval.force st arg, Eval.force st family) with
          | (Term.VCon (id, []) as value), Term.VPi _ ->
              let ctor = Term.constructor_info st id in
              let info = Term.datatype_info st ctor.datatype in
              if
                ctor.fields = 0 && info.defined && info.indices = 0
                && not info.record
              then tag := Some value
          | _ -> raise Term.Mismatch)
    in
    match (result, !tag) with
    | Unify.Fits, Some value ->
        Unify.trial ~commit:true st (fun () ->
            Unify.equate st ctx.level arg value;
            match Eval.force st family with
            | Term.VPi _ -> ()
            | _ -> raise Term.Mismatch)
        = Unify.Fits
    | _ -> false
  in
  Options.cubical e.options = `None
  && st.operand_capture = None
  && (not (Eval.rewriting_active st))
  &&
  match Eval.force st family with
  | Term.VBlocked (_, spine, _) -> (
      match index spine with Some arg -> probe arg | None -> false)
  | _ -> false

(* Pruning replaces a metavariable with one that uses fewer variables.
   Its type can become known later. For an empty eta record the unique
   constructor needs no new fields in the smaller context. *)
let pruned_unit e original found type_ =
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
          (Session.constructor_of e id).Term.fields = 0
      | _ -> false)
  | _ -> false

(* Pruning under a lambda can leave its body as a fresh hole with
   the original birth. Only a fieldless eta record has a canonical
   constructor that needs no new obligations in the smaller scope. *)
let solve_pruned_body e ctx original found value expected =
  original >= 0 && original <> found
  && (not (Term.meta_frozen e.Session.core found))
  && pruned_unit e original found expected
  &&
  match Unify.singleton_term e.core ctx.Context.level expected with
  | Some term ->
      Unify.try_equate e.core ctx.level value (Session.eval e ctx term)
  | None -> false

(* A solved value may still contain unsolved metas. Generalizable
   variables kept by the session do not delay the obligation. *)
let solution_has_meta e level solution =
  if e.Session.core.operand_capture = None && not (Eval.rewriting_active e.core)
  then
    Eval.readback_has_meta e.core level
      (fun id -> not (Session.Ids.mem e.session.kept_types id))
      solution
  else Session.term_has_meta e (Eval.quote e.core level solution)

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
let omitted_meta e ctx token (binder : Term.binder) (closure : Term.closure)
    type_ =
  Session.erased_position e binder.erased (fun () ->
      let meta = typed_meta e ctx token type_ in
      (match binder.tactic with
      | None -> ()
      | Some tactic ->
          e.Session.hooks.run_tactic e ctx token
            (Eval.eval e.core closure.Term.env tactic)
            meta type_);
      meta)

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
