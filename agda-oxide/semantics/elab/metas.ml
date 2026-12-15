(* In monomorphic modules an inferred universe level cannot depend on any
   local variable. Ordinary term metavariables keep their scope. *)
let fresh_universe_level e ctx =
  let level =
    if Options.universe_polymorphism e.Session.options then
      Session.eval e ctx (Session.fresh_meta e ctx)
    else Core.VFlex (Core.fresh_meta e.core, [])
  in
  (match level with
  | Core.VFlex (id, arguments) when Options.cumulativity e.options ->
      Core.mark_default_level e.core id (List.length arguments)
  | _ -> ());
  level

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
  let term = fresh_argument e ctx in
  let meta = Session.eval e ctx term in
  (if Options.cumulativity e.options then
     match (meta, Core.force e.core type_) with
     | Core.VFlex (id, spine), Core.VDef (level, [])
       when level = Core.level_type ->
         Core.mark_default_level e.core id (List.length spine)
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

let solution_erasure ~index e ctx position expected solution =
  let core = e.Session.core in
  let status = ref Usable in
  let wait () = if !status = Usable then status := Waiting in
  let depth = Core.depth core in
  let name ~position id =
    if Session.Ids.mem e.session.erased id then
      match position with
      | Strong -> raise Erased_head
      | Weak -> status := Erasure_constraint
      | Undetermined -> wait ()
  in
  let rec check ctx ~position expected value =
    Core.tick core;
    Core.enter core;
    (match Core.force core value with
    | Core.VCall _ | Core.VField_transport _ -> assert false
    | Core.VDef (id, _) when id = Core.erased -> ()
    | Core.VDef (id, spine) ->
        name ~position id;
        let global = Core.global core id in
        let position =
          match global.Core.definition with
          | Core.Datatype _ -> position
          | _ -> weaken position
        in
        check_spine ctx ~position
          (Core.VDef (id, []))
          (Some global.type_value) (List.rev spine)
    | Core.VBlocked (id, spine, blocker) ->
        let position =
          if blocker = Core.rigid then position else Undetermined
        in
        name ~position id;
        check_spine ctx ~position:(weaken position)
          (Core.VBlocked (id, [], blocker))
          (Some (Core.global core id).Core.type_value) (List.rev spine)
    | Core.VCon (id, fields) ->
        name ~position id;
        let info = Session.constructor_of e id in
        let signature = (Core.global core id).Core.type_value in
        let type_ =
          if info.Core.parameters = 0 then Some signature
          else
            match Option.map (Core.force core) expected with
            | Some (Core.VDef (data, spine)) when data = info.datatype ->
                Some
                  (List.fold_left (Session.instantiate_pi e) signature
                     (Context.take info.parameters
                        (Session.arguments_of_spine e spine)))
            | _ -> None
        in
        check_spine ctx ~position
          (Core.VCon (id, []))
          type_
          (List.rev_map (fun field -> Core.EApp field) fields)
    | Core.VRigid (level, spine) ->
        let type_ =
          if level >= 0 && level < ctx.Context.level then (
            if (Context.slot_binder ctx level).Core.erased then
              raise Erased_variable;
            Some (Context.slot_type ctx level))
          else None
        in
        check_spine ctx ~position:(weaken position)
          (Core.VRigid (level, []))
          type_ (List.rev spine)
    | Core.VLam (binder, closure) ->
        let domain, body_type =
          match Option.map (Core.force core) expected with
          | Some (Core.VPi (_, domain, body)) ->
              ( domain,
                Some (Core.instantiate core body (Core.VRigid (ctx.level, [])))
              )
          | _ -> (Core.VDef (Core.erased, []), None)
        in
        let body =
          Core.instantiate core closure (Core.VRigid (ctx.level, []))
        in
        check
          (Session.bind e ctx binder.Core.name binder domain)
          ~position body_type body
    | Core.VPi (binder, domain, closure) ->
        if not binder.Core.erased then
          check ctx
            ~position:(if binder.irrelevant then weaken position else position)
            None domain;
        let body =
          Core.instantiate core closure (Core.VRigid (ctx.level, []))
        in
        check (Session.bind e ctx binder.name binder domain) ~position None body
    | Core.VFlex (meta, spine) ->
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
                 | Core.VFlex (id, _) -> id = meta
                 | _ -> false)
               e.obligations
        then
          check_spine ctx ~position
            (Core.VFlex (meta, []))
            None (List.rev spine)
        else if not (Core.meta_frozen core meta) then wait ()
    | Core.VSort
        (Core.VUniverse level | Core.VProposition level | Core.VStrict level) ->
        check ctx ~position None level
    | Core.VLevel (_, atoms) ->
        List.iter (fun (atom, _) -> check ctx ~position None atom) atoms
    | Core.VSort _ | Core.VLit _ -> ());
    Core.restore_depth core (Core.depth core - 1)
  and check_spine ctx ~position head type_ = function
    | [] -> ()
    | Core.EApp argument :: rest -> (
        let argument = Core.force_operand e.Session.core argument in
        Core.tick core;
        match Option.map (Core.force core) type_ with
        | Some (Core.VPi (binder, domain, codomain)) ->
            if not binder.Core.erased then
              check ctx
                ~position:
                  (if binder.irrelevant then weaken position else position)
                (Some domain) argument;
            if rest <> [] then
              check_spine ctx ~position
                (Core.apply core head argument)
                (Some (Core.instantiate core codomain argument))
                rest
        | _ ->
            check ctx ~position:Undetermined None argument;
            check_spine ctx ~position head None rest)
    | (Core.EProj (_, projection) as field) :: rest ->
        Core.tick core;
        name ~position projection;
        if rest <> [] then
          let type_ =
            Option.bind type_ (fun type_ ->
                Session.spine_type e type_ head [ field ])
          in
          check_spine ctx ~position (Core.apply_elim core head field) type_ rest
  in
  Fun.protect
    ~finally:(fun () -> Core.restore_depth core depth)
    (fun () -> check ctx ~position (Some expected) solution);
  !status

let usable_index_solution ?expected e ctx slot value =
  e.Session.compile_time > 0
  || (not (Options.erasure e.options))
  || (Context.slot_binder ctx slot).Core.erased
  ||
  try
    let type_ =
      match expected with Some t -> t | None -> Context.slot_type ctx slot
    in
    solution_erasure ~index:true e ctx Strong type_ value = Usable
  with Erased_head | Erased_variable -> false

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
  | Some (tactic : Parse.expr) when visibility <> Core.Implicit ->
      Session.warn e tactic.first Warnings.UselessTactic
        "Ignoring `tactic' attribute for non-hidden (explicit or instance) \
         binder";
      None
  | tactic -> tactic

(* agx runs tactics on relevant arguments only. *)
let refuse_tactic_binder e token (binder : Core.binder) =
  if Option.is_some binder.Core.tactic && binder.irrelevant then
    Session.unsupported e token "a tactic on an irrelevant argument"

(* An omitted hidden argument: a metavariable of its type. When the binder
   has a tactic, Agda's [implicitNamedArgs] runs it on the metavariable at
   once, under the argument's modality. Only a relevant hidden binder keeps
   a tactic. *)
let omitted_meta e ctx token (binder : Core.binder) (closure : Core.closure)
    type_ =
  Session.erased_position e binder.Core.erased (fun () ->
      let meta = typed_meta e ctx token type_ in
      (match binder.tactic with
      | None -> ()
      | Some tactic ->
          e.Session.hooks.run_tactic e ctx token
            (Core.eval e.core closure.Core.env tactic)
            meta type_);
      meta)

(* An omitted hidden irrelevant argument, or an omitted irrelevant field: as
   upstream, a metavariable that must be solved, so evidence is required
   even though its value is erased. Conversion can solve it from erased
   evidence that it meets. *)
let irrelevant_meta e ctx token ~erased type_ =
  let id = Core.meta_count e.Session.core in
  e.erasing <- e.erasing + 1;
  let meta =
    Session.erased_position e erased (fun () -> typed_meta e ctx token type_)
  in
  e.erasing <- e.erasing - 1;
  Core.mark_irrelevant_goal e.core id;
  Core.App (Core.Def Core.erased, meta)

(* Make the type of a solution agree with the type its position demands.
   A solution that is a function has no type to read off, but against a
   function type its body can be examined under the bound variable: that is
   how [λ x → B x] tells the level of [B]. [false] when nothing could be
   read. *)
let rec conform ?(unused_domain_sort = false) e ctx token solution expected =
  match Core.force e.Session.core solution with
  | Core.VLam _ as solution -> (
      match Core.force e.core expected with
      | Core.VPi (binder, domain, closure)
        when binder.Core.irrelevant && e.core.faces.is_one >= 0
             && Option.is_some (Core.is_one_type e.core domain)
             && Option.is_some
                  (Session.path_type e
                     (Core.instantiate e.core closure
                        (Core.VDef (Core.erased, [])))) ->
          (* A solution taken from a subtype can be well typed only where
             its face holds. Specialize both the body and its expected
             type, just as conversion specializes partial elements. *)
          let face = Option.get (Core.is_one_type e.core domain) in
          let proof = Core.VDef (Core.erased, []) in
          let endpoints = e.core.faces.endpoints in
          let maps =
            Option.value ~default:[ [] ] (Core.face_maps e.core face)
          in
          List.fold_left
            (fun checked map ->
              let restricted =
                List.fold_left
                  (fun ctx (slot, positive) ->
                    let point =
                      if positive then endpoints.Core.one else endpoints.zero
                    in
                    Session.refine e ctx ~flexible:slot slot
                      (Core.VDef (point, [])))
                  ctx map
              in
              conform e restricted token
                (Session.refresh e restricted
                   (Core.apply e.core solution proof))
                (Session.refresh e restricted
                   (Core.instantiate e.core closure proof))
              && checked)
            true maps
      | Core.VPi (binder, domain, closure) ->
          let variable = Core.VRigid (ctx.Context.level, []) in
          conform e
            (Session.bind e ctx "" binder domain)
            token
            (Core.apply e.core solution variable)
            (Core.instantiate e.core closure variable)
      (* An inferred path lambda can fix omitted endpoints, even when its
         original equation only exposed a face of the surrounding square. *)
      | expected -> (
          match Session.path_type e expected with
          | Some (_, _, left, right) ->
              let ends = e.core.faces.endpoints in
              if ends.zero >= 0 && ends.one >= 0 then (
                let check point endpoint =
                  Session.unify e ctx token
                    (Core.apply e.core solution (Core.VDef (point, [])))
                    endpoint
                in
                check ends.zero left;
                check ends.one right;
                true)
              else false
          | None -> false))
  | _ when Option.is_some (Sizes.size_type e expected) ->
      (* A size has a size type; the bound of [Size< u] is a size
         constraint ([Sizes.bounded_meta]). *)
      true
  | solution -> (
      match Session.type_of e ctx solution with
      | Some inferred ->
          (* Only an omitted domain in a discarded signature sort owns
             this fresh level. A Setω solution has no finite level to
             infer. Close the unused placeholder without equating the
             domain's actual sort with a finite universe. *)
          (match (inferred, expected) with
          | ( Core.VSort (Core.VOmega _),
              Core.VSort (Core.VUniverse (Core.VFlex (meta, _) as level)) )
            when unused_domain_sort && not (Core.meta_solved e.core meta) ->
              Session.unify e ctx token level Core.zero_level
          | _ ->
              if not (Sizes.size_sort e ctx inferred expected) then
                if Options.cumulativity e.options then
                  Sizes.subtype e ctx token inferred expected
                else Session.unify e ctx token inferred expected);
          true
      | None -> false)

(* A metavariable whose type is a record with eta-equality is the record's
   constructor applied to metavariables for its fields, since every value of
   the record is. For a record without fields that settles it, which is how
   [_ : ⊤] is known. A generalizable record instead stands for the whole
   implicit argument. Expanding it would leave unrelated field metas. *)
let expand_eta e meta obligation =
  let ctx = obligation.Session.obligation_ctx in
  let token = obligation.obligation_token in
  let eta_record type_ =
    match Core.force e.Session.core type_ with
    | Core.VDef (data, spine) -> (
        match Session.datatype_of e data with
        | Some
            ({ Core.record = true; Core.eta = true; Core.defined = true; _ } as
             info) ->
            Some (info, spine)
        | _ -> None)
    | _ -> None
  in
  (* The record's constructor applied to a fresh metavariable per field. *)
  let record_value inner (info : Core.datatype) spine =
    Core.tick e.core;
    let constructor = info.Core.constructors.(0) in
    let type_ =
      ref
        (List.fold_left (Session.instantiate_pi e)
           (Core.global e.core constructor).Core.type_value
           (Context.take info.parameters (Session.arguments_of_spine e spine)))
    in
    let term = ref (Core.Con constructor) in
    for _ = 1 to (Session.constructor_of e constructor).Core.fields do
      match Core.force e.core !type_ with
      | Core.VPi (binder, domain, closure) ->
          let field =
            let erased =
              binder.Core.erased
              || obligation.obligation_mode = Session.Compile_time
            in
            if binder.irrelevant then
              irrelevant_meta e inner token ~erased domain
            else
              Session.erased_position e erased (fun () ->
                  typed_meta e inner token domain)
          in
          term := Core.App (!term, field);
          type_ := Core.instantiate e.core closure (Session.eval e inner field)
      | _ -> raise (Core.Internal "record constructor arity")
    done;
    !term
  in
  let first = Core.meta_count e.core in
  (* The field metavariables stand in for [meta]: the declaration that owns
     [meta] owns them too. *)
  let equate solution =
    let depth = Core.depth e.core in
    (try
       Core.equate e.core ctx.Context.level obligation.obligation_meta
         (Session.eval e ctx solution)
     with Core.Mismatch -> Core.restore_depth e.core depth);
    Core.adopt_metas e.core ~first meta
  in
  (* A function into an eta record is a function to the constructor applied
     to fields that are functions of the same arguments. Upstream expands a
     metavariable of type [Δ → R] in this way only once an equation projects
     it, as [?f x .π = t] does, so only such a metavariable is expanded. *)
  let projected () =
    List.exists
      (fun (equation : Core.postponed) ->
        Core.tick e.core;
        let projects value =
          match Core.force e.core value with
          | Core.VFlex (found, spine) ->
              Int.equal found meta
              && List.exists
                   (function Core.EProj _ -> true | Core.EApp _ -> false)
                   spine
          | _ -> false
        in
        projects equation.Core.left || projects equation.right)
      (Core.postponed e.core)
  in
  let rec function_value inner binders type_ =
    match Core.force e.core type_ with
    | Core.VPi (binder, domain, closure) ->
        let variable = Core.VRigid (inner.Context.level, []) in
        function_value
          (Session.bind e inner binder.Core.name binder domain)
          (binder :: binders)
          (Core.instantiate e.core closure variable)
    | result -> (
        match eta_record result with
        | Some (info, spine) ->
            let body = record_value inner info spine in
            Some
              (List.fold_left
                 (fun body binder -> Core.Lam (binder, body))
                 body binders)
        | None -> None)
  in
  if not (Session.Ids.mem e.session.kept_types meta) then
    match Core.force e.core obligation.obligation_type with
    | Core.VDef _ as type_ -> (
        match eta_record type_ with
        | Some (info, spine) -> equate (record_value ctx info spine)
        | None -> ())
    | Core.VPi _ as type_ -> (
        match Core.singleton_term e.core ctx.level type_ with
        | Some solution -> equate solution
        | None when projected () -> (
            match function_value ctx [] type_ with
            | Some solution -> equate solution
            | None -> ())
        | None -> ())
    | _ -> ()

(* Inverting a call through a clause ([Unify.invert_clause]) solves a
   metavariable with the clause's patterns, which hold fresh metavariables
   for the pattern variables. The core does not know their types. When such
   a solution is a constructor of a record with eta, its fields have the
   types of the constructor's telescope: give each unsolved field that no
   obligation covers its type, so that a field of a record type with eta,
   such as the [Lift ⊤] of [Sets zero] in [Data.Product.Nary], is expanded
   as Agda expands the metavariables it creates. Fields that are themselves
   such constructors are followed, and the type of any other field is
   compared with the field's type. [true] when one was added. *)
let adopt_record_fields e ~covered obligation solution =
  let added = ref false in
  let known meta = Hashtbl.mem covered meta in
  let rec adopt value expected =
    Core.tick e.Session.core;
    match (Core.force e.core value, Core.force e.core expected) with
    | Core.VFlex (meta, _), _ when not (known meta) ->
        let adopted =
          {
            obligation with
            Session.obligation_meta = value;
            Session.obligation_unused_sort = false;
            Session.obligation_type = expected;
          }
        in
        Hashtbl.replace covered meta adopted;
        e.obligations <- adopted :: e.obligations;
        added := true
    | Core.VCon (constructor, fields), Core.VDef (data, spine)
      when (Session.constructor_of e constructor).Core.datatype = data -> (
        match Session.datatype_of e data with
        | Some
            ({ Core.record = true; Core.eta = true; Core.defined = true; _ } as
             info) ->
            let type_ =
              ref
                (List.fold_left (Session.instantiate_pi e)
                   (Core.global e.core constructor).Core.type_value
                   (Context.take info.Core.parameters
                      (Session.arguments_of_spine e spine)))
            in
            List.iter
              (fun field ->
                match Core.force e.core !type_ with
                | Core.VPi (_, domain, closure) ->
                    adopt field domain;
                    type_ := Core.instantiate e.core closure field
                | _ -> raise (Core.Internal "record constructor arity"))
              (Core.rev_values e.Session.core fields [])
        | _ -> ())
    | Core.VFlex (meta, _), _ -> (
        (* A metavariable with an obligation already has a type, such as
           the [Set a] of a generalized [A]. That obligation may come from
           an enclosing context, as a generalized variable's comes from
           outside the signature's binders: its type is still the type of
           the same metavariable application. *)
        match Hashtbl.find_opt covered meta with
        | Some other
          when other.Session.obligation_ctx.level
               <= obligation.Session.obligation_ctx.level
               &&
               let level = obligation.obligation_ctx.level in
               Core.equal_terms
                 (Core.quote e.core level value)
                 (Core.quote e.core level other.obligation_meta) ->
            Session.unify e obligation.obligation_ctx
              obligation.obligation_token other.obligation_type expected
        | _ -> ())
    | Core.VCon _, _ -> ()
    | _ ->
        (* A pattern variable stood for this part, so its type was never
           compared with the field's: that fixes levels such as the [l] of
           [Set l] in [Sets]. *)
        ignore
          (conform e obligation.obligation_ctx obligation.obligation_token value
             expected)
  in
  (match Core.force e.core solution with
  | Core.VCon _ -> adopt solution obligation.obligation_type
  | _ -> ());
  !added

(* Pruning replaces a metavariable with one that uses fewer variables.
   Its type can become known later. For an empty eta record the unique
   constructor needs no new fields in the smaller context. *)
let pruned_unit e original found type_ =
  Core.meta_birth e.Session.core found = original
  && (not (Session.Ids.mem e.session.kept_types original))
  &&
  match Core.force e.core type_ with
  | Core.VDef (data, _) -> (
      match Session.datatype_of e data with
      | Some
          {
            Core.record = true;
            Core.defined = true;
            Core.eta = true;
            Core.constructors = [| id |];
            _;
          } ->
          (Session.constructor_of e id).Core.fields = 0
      | _ -> false)
  | _ -> false

(* A solved value may still contain unsolved metas. Generalizable
   variables kept by the session do not delay the obligation. *)
let solution_has_meta e level solution =
  if e.Session.core.operand_capture = None && not (Core.rewriting_active e.core)
  then
    Core.readback_has_meta e.core level
      (fun id -> not (Session.Ids.mem e.session.kept_types id))
      solution
  else Session.term_has_meta e (Core.quote e.core level solution)

let settle e =
  let progress = ref true in
  while !progress do
    let adopted = ref false in
    let solved = Core.solved_count e.Session.core in
    let pending = List.rev e.obligations in
    (* The unsolved metavariables that an obligation already covers. *)
    let covered = Hashtbl.create 16 in
    List.iter
      (fun obligation ->
        match Core.force e.core obligation.Session.obligation_meta with
        | Core.VFlex (meta, _) -> Hashtbl.replace covered meta obligation
        | _ -> ())
      pending;
    e.obligations <- [];
    List.iter
      (fun obligation ->
        match
          ( Core.force e.core obligation.Session.obligation_meta,
            obligation.obligation_meta )
        with
        | Core.VFlex (found, _), Core.VFlex (original, _)
          when Int.equal found original
               || pruned_unit e original found obligation.obligation_type ->
            expand_eta e found obligation;
            e.obligations <- obligation :: e.obligations
        | solution, _ ->
            (* Solved, if only to another metavariable: one that stands for
               a generalizable variable has a type to compare with. *)
            (* The interval [I : IUniv] as the type of an unannotated
               binder. agx gave the binder [Set ℓ] for a fresh [ℓ], which
               only the sort of the function type reads: a function type
               out of [I] has the sort of its codomain, as one out of
               [Set lzero] does. *)
            let interval =
              obligation.obligation_binder
              && Options.cubical e.options <> `None
              &&
              match
                (Core.force e.core solution, obligation.obligation_type)
              with
              | Core.VDef (id, []), Core.VSort (Core.VUniverse level)
                when (Core.global e.core id).Core.definition
                     = Core.Primitive Core.Interval_type -> (
                  try
                    Core.equate e.core obligation.obligation_ctx.level level
                      Core.zero_level;
                    true
                  with Core.Mismatch -> false)
              | _ -> false
            in
            if interval then ()
            else
              let waiting_for_erasure =
                needs_erasure_check obligation
                && check_solution_erasure e obligation solution <> Usable
              in
              if
                (not
                   (conform
                      ~unused_domain_sort:obligation.obligation_unused_sort e
                      obligation.obligation_ctx obligation.obligation_token
                      solution obligation.obligation_type))
                (* Not readable yet when the solution still has unsolved
                   parts, or when it is a function type whose sort waits
                   for the level of a variable's type, as the [B → A] of
                   [∀ {A} (f : B → A) → ! ≡ f] does until [!] fixes [A] in
                   [Set]. Try again after more is known: Agda compares the
                   sort of such a solution when it solves the type. *)
                && (solution_has_meta e obligation.obligation_ctx.level solution
                   ||
                   match Core.force e.core solution with
                   | Core.VPi _ -> true
                   | _ -> false)
                || waiting_for_erasure
              then e.obligations <- obligation :: e.obligations;
              if adopt_record_fields e ~covered obligation solution then
                adopted := true)
      pending;
    progress :=
      (Core.solved_count e.core <> solved || !adopted) && e.obligations <> []
  done

(* Expand the unsolved metavariables of a record type with eta that
   [left] or [right] projects, as Agda does when it compares a projection
   of one: [_ls .fst] against [ls .snd .fst] solves the field once [_ls] is
   a pair. [true] when one was expanded. *)
let expand_projected e ctx left right =
  let projected = ref [] in
  let rec visit = function
    | Core.Proj (record, _, _) ->
        (match fst (Core.spine_view [] record) with
        | Core.Meta meta when not (List.mem meta !projected) ->
            projected := meta :: !projected
        | _ -> ());
        visit record
    | Core.App (fn, argument) | Core.Pi (_, fn, argument) ->
        visit fn;
        visit argument
    | Core.Lam (_, body)
    | Core.Sort (Core.Universe body | Core.Proposition body | Core.Strict body)
      ->
        visit body
    | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _ | Core.Meta _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        ()
  in
  visit (Core.quote e.Session.core ctx.Context.level left);
  visit (Core.quote e.core ctx.level right);
  match !projected with
  | [] -> false
  | metas ->
      let solved = Core.solved_count e.core in
      List.iter
        (fun obligation ->
          match
            ( Core.force e.core obligation.Session.obligation_meta,
              obligation.obligation_meta )
          with
          | Core.VFlex (found, _), Core.VFlex (original, _)
            when Int.equal found original && List.mem found metas ->
              expand_eta e found obligation
          | _ -> ())
        e.obligations;
      Core.solved_count e.core <> solved

(* The sort of a function type. A codomain level that still has a
   metavariable is first given the chance to be known: a binder written
   without a type has usually been determined by the codomain already, and
   only the obligation that fixes its universe is outstanding. What remains a
   metavariable after that mentions the bound variable only because
   metavariables are applied to every variable in scope; it is equated with
   one that cannot mention it. *)
let used_function_sort e ctx domain codomain =
  let core = e.Session.core in
  if Session.open_codomain_level e ctx codomain then settle e;
  (* Agda's piSort' distinguishes rigid occurrences from those in a
     metavariable's arguments. A maximum containing the bound level as
     an atom cannot be strengthened, even if another atom is still open. *)
  let rigid_summand level =
    match Core.force core level with
    | Core.VLevel (_, atoms) ->
        List.exists
          (fun (atom, _) ->
            Core.tick core;
            match atom with
            | Core.VRigid (slot, []) -> slot = ctx.level
            | _ -> false)
          atoms
    | _ -> false
  in
  let codomain =
    match codomain with
    | (Core.VUniverse level | Core.VProposition level)
      when Session.open_codomain_level e ctx codomain
           && not (rigid_summand level) -> (
        let outer = fresh_universe_level e ctx in
        (* The outer level replaces the codomain's. When that is the level
           of a sort left to be inferred, so is the outer one. *)
        (match (Core.force core level, outer) with
        | Core.VFlex (meta, _), Core.VFlex (replacement, _)
          when Sizes.is_open_sort e meta ->
            Session.Ids.replace e.session.open_sorts replacement ()
        | _ -> ());
        let depth = Core.depth core in
        match Core.equate core (ctx.level + 1) level outer with
        | () -> (
            match codomain with
            | Core.VProposition _ -> Core.VProposition outer
            | _ -> Core.VUniverse outer)
        | exception Core.Mismatch ->
            Core.restore_depth core depth;
            codomain)
    | codomain -> codomain
  in
  Core.pi_sort core ctx.level domain codomain

(* The sort of a signature is unused. Its level can depend on any argument,
   including the index of a type family. Leave that level unconstrained. *)
let function_sort_error e ctx domain codomain =
  Printf.sprintf "funSort %s %s is not a valid sort"
    (Session.show e ctx (Core.VSort domain))
    (Session.show e ctx (Core.VSort codomain))

let function_sort e ctx token domain codomain =
  if e.Session.sorts_unused && not e.core.level_universe then Core.VOmega 0
  else
    try
      if e.sorts_unused then
        Core.pi_sort e.core ctx.Context.level domain codomain
      else used_function_sort e ctx domain codomain
    with Core.Invalid_function_sort ->
      Session.fail e token (function_sort_error e ctx domain codomain)

(* Within a nested definition, a metavariable that stands in for one born
   before [first] belongs to the enclosing declaration, which checks it. *)
let unsolved e first limit =
  for meta = first to limit - 1 do
    if
      not
        (Core.meta_solved e.Session.core meta
        || Core.meta_frozen e.core meta
        || (match e.cumulative_mutual with
           | Some start ->
               Core.meta_birth e.core meta >= start
               && Core.default_level_arity e.core meta >= 0
           | None -> false)
        || (e.nesting > 0 && Core.meta_birth e.core meta < first))
    then unsolved_argument e (Core.meta_origin e.core meta)
  done

let settle_constructors e =
  match e.Session.constructor_obligations with
  | [] -> false
  | pending ->
      let progressed = ref false in
      e.constructor_obligations <- [];
      let waiting =
        List.filter
          (fun obligation ->
            let resolved = e.hooks.resolve_constructor e obligation in
            if resolved then progressed := true;
            not resolved)
          pending
      in
      e.constructor_obligations <- e.constructor_obligations @ waiting;
      !progressed

(* Oldest first, so that an instance found earlier can inform a later one. *)
let settle_instances e =
  match e.Session.instance_obligations with
  | [] -> false
  | pending ->
      let progressed = ref false in
      e.instance_obligations <- [];
      let waiting =
        List.filter
          (fun obligation ->
            let solved = e.hooks.resolve_instance e ~final:false obligation in
            if solved then progressed := true;
            not solved)
          (List.rev pending)
      in
      e.instance_obligations <- e.instance_obligations @ List.rev waiting;
      !progressed

let instance_meta (obligation : Session.instance_obligation) =
  match obligation.Session.instance_meta with
  | Core.VFlex (meta, _) -> meta
  | _ -> raise (Core.Internal "instance obligation without a metavariable")

(* Report the first instance due now that its search still cannot settle. *)
let finish_instances e due =
  let pending = List.rev e.Session.instance_obligations in
  List.iter
    (fun obligation ->
      if due (instance_meta obligation) then
        if e.hooks.resolve_instance e ~final:true obligation then
          e.instance_obligations <-
            List.filter
              (fun other -> other != obligation)
              e.instance_obligations)
    pending

let ambiguous_constructor e obligation =
  match obligation.Session.constructor_operands with
  | Session.Postponed_lambda _
    when match Core.force e.Session.core obligation.constructor_type with
         | Core.VFlex _ -> true
         | _ -> false ->
      (* No use fixed even that the lambda is a function. Agda leaves its
         check postponed and reports the constraint. *)
      Session.fail e obligation.constructor_token "unsolved constraint"
  | Session.Postponed_lambda _ ->
      (* Nothing settled its type: check it as it stands, which reports
         what it cannot match on. *)
      e.constructor_obligations <-
        List.filter (fun other -> other != obligation) e.constructor_obligations;
      e.hooks.force_lambda e obligation
  | Session.Postponed_record _ ->
      Session.fail e obligation.constructor_token
        "ambiguous record expression: the fields match multiple records"
  | Session.Postponed_projection _ ->
      let token = obligation.constructor_token in
      Session.fail e token
        (Printf.sprintf
           "cannot resolve the overloaded projection %s: the type of its \
            principal argument is not yet known"
           (Session.text e token))
  | Session.Bare_constructor _ | Session.Written_constructor _ ->
      Session.fail e obligation.constructor_token
        "ambiguous constructor: the expected type is not yet known"

(* When checking a saved variable type, the constructor tokens only belong
   to that source. Settle its choices before returning to the caller's file. *)
let rec finish_constructor_scope e =
  match e.Session.constructor_obligations with
  | [] -> ()
  | obligation :: _ ->
      settle e;
      if settle_constructors e then finish_constructor_scope e
      else (
        ambiguous_constructor e obligation;
        finish_constructor_scope e)

let retry_equations e =
  match Core.retry e.Session.core with
  | Some equation ->
      let names = Context.generic_names equation.Core.level in
      Session.fail e equation.origin
        (Printf.sprintf "%s !=< %s"
           (Session.render_term e names
              (Core.quote e.core equation.level equation.left))
           (Session.render_term e names
              (Core.quote e.core equation.level equation.right)))
  | None -> ()

let settle_pending ~defer e =
  (* A postponed equation that is solved now may solve a metavariable whose
     type holds an obligation, and settling an obligation may let another
     equation through: both are repeated until neither changes anything. *)
  let rec settle_and_retry () =
    settle e;
    let solved = Core.solved_count e.Session.core in
    let resolved = settle_constructors e in
    let found = settle_instances e in
    retry_equations e;
    if
      resolved || found
      || Core.solved_count e.core <> solved
      || (not defer)
         && Core.postponed e.core <> []
         && Core.try_stuck_family
              ~projection:(Session.Ids.find_opt e.session.fields)
              e.core
    then settle_and_retry ()
  in
  settle_and_retry ()

(* Cumulativity leaves the universe of an implicit argument underconstrained.
   Default only level metas whose remaining constraints permit zero. A level
   that still occurs in the type of an open term meta must wait for that
   term, which can supply a higher lower bound. *)
let default_levels e first due =
  let core = e.Session.core in
  let can_default id =
    due (Core.meta_birth core id)
    && Core.level_can_default core id
    && not
         (List.exists
            (fun obligation ->
              Core.tick core;
              match Core.force core obligation.Session.obligation_meta with
              | Core.VFlex _ ->
                  Core.readback_has_meta core obligation.obligation_ctx.level
                    (( = ) id) obligation.obligation_type
              | _ -> false)
            e.obligations)
  in
  for id = first to Core.meta_count core - 1 do
    Core.tick core;
    let arity = Core.default_level_arity core id in
    if arity >= 0 && can_default id then Core.default_level core id arity
  done;
  List.iter
    (fun obligation ->
      match
        ( Core.force core obligation.Session.obligation_type,
          Core.force core obligation.obligation_meta )
      with
      | Core.VDef (level, []), Core.VFlex (id, spine)
        when level = Core.level_type && can_default id
             && List.for_all (function Core.EApp _ -> true | _ -> false) spine
        ->
          Core.default_level core id (List.length spine)
      | _ -> ())
    e.obligations

(* Finish a declaration: settle type obligations, retry postponed equations,
   and require every metavariable created since [mark] to be solved. With
   [defer], unsolved ones are left for the definition that follows a
   signature; the caller must check them then. *)
let finish_declaration ?wait_for ?(defer = false) ?(also = []) e mark =
  let settle_and_retry () = settle_pending ~defer e in
  settle_and_retry ();
  (if
     Options.cumulativity e.Session.options
     && Option.is_none e.cumulative_mutual
   then
     let first =
       List.fold_left (fun first (other, _) -> min first other) mark also
     in
     let due meta =
       meta >= mark
       || List.exists (fun (first, limit) -> meta >= first && meta < limit) also
     in
     let rec default () =
       let solved = Core.solved_count e.core in
       default_levels e first due;
       if Core.solved_count e.core <> solved then (
         settle_and_retry ();
         default ())
     in
     default ());
  if not defer then (
    (* Size metavariables are solved once the declaration is checked;
       outside a local block, those left unconstrained become ∞. *)
    if !(e.Session.size_constraints) <> [] || Sizes.active e then (
      Sizes.solve
        ~due:(fun meta -> meta >= mark)
        e
        ~default:(e.nesting = 0 && e.deferred = []);
      settle_and_retry ());
    (* A pattern lambda in quoteTerm can finish while the surrounding
       signature still relies on its unresolved type obligations. *)
    let complete =
      e.nesting = 0 && e.deferred = [] && e.quoted_patterns = None
    in
    let due meta =
      complete || meta >= mark
      || List.exists (fun (first, limit) -> meta >= first && meta < limit) also
    in
    if e.instance_obligations <> [] then (
      finish_instances e due;
      settle_and_retry ());
    (* Ranges left open by an earlier signature are due now as well. *)
    let due_obligation obligation =
      let meta = obligation.Session.constructor_meta in
      meta >= mark
      || List.exists (fun (first, limit) -> meta >= first && meta < limit) also
    in
    (* A postponed lambda is checked as it stands, and what it solves can
       settle the rest. *)
    let rec force_lambdas () =
      match
        List.find_opt
          (fun obligation ->
            due_obligation obligation
            &&
            match obligation.Session.constructor_operands with
            | Session.Postponed_lambda _ -> true
            | Session.Postponed_record _ | Session.Postponed_projection _
            | Session.Bare_constructor _ | Session.Written_constructor _ ->
                false)
          (List.rev e.constructor_obligations)
      with
      | Some obligation ->
          ambiguous_constructor e obligation;
          settle_and_retry ();
          force_lambdas ()
      | None -> ()
    in
    force_lambdas ();
    List.iter
      (fun obligation ->
        if due_obligation obligation then ambiguous_constructor e obligation)
      e.constructor_obligations;
    List.iter (fun (first, limit) -> unsolved e first limit) also;
    unsolved e mark (Core.meta_count e.core);
    Sizes.retry_domain_checks e ~complete:(complete && e.pending = []);
    if complete then (
      (* A solution awaiting its quantity check may have a blocked head
         whose clauses are still to come. Keep such checks until the group
         can no longer learn anything from a following declaration. *)
      e.obligations <- List.filter needs_erasure_check e.obligations;
      if e.pending = [] then (
        List.iter (finish_solution_erasure e) (List.rev e.obligations);
        e.obligations <- []);
      (match !(e.size_constraints) with
      | c :: _ -> Sizes.cannot_solve e c "unsolved"
      | [] -> ());
      match Core.postponed e.core with
      | equation :: _ as pending ->
          let rec blocked = function
            (* Lossy unification retains the original call around the
               blocked value. Only the same pending definition can wait. *)
            | Core.VCall (_, _, value) when Option.is_some wait_for ->
                Core.tick e.core;
                blocked value
            | Core.VBlocked (_, _, blocker) -> (
                match wait_for with
                | Some id -> blocker = Core.undefined id
                | None -> false)
            | _ -> false
          in
          let waits (eq : Core.postponed) =
            Core.tick e.core;
            ((not eq.Core.guarded) && (blocked eq.left || blocked eq.right))
            || Option.is_some e.cumulative_mutual
               && Core.is_level_equation e.core eq
          in
          if not (List.for_all waits pending) then
            Session.fail e equation.Core.origin "unsolved constraint"
      | [] -> ()))

(* Refine a type that is still a metavariable to a function type. The new
   domain and codomain live in that metavariable's own scope, so the solution
   never mentions a variable the metavariable cannot see. Returns the
   function type to use, or [None] when the type is no metavariable. A
   metavariable applied to a non-pattern spine, as [_B v (suc n)], cannot be
   solved yet: the equation waits, and the application goes on at the new
   function type, as Agda postpones it until the type is known. With
   [guard], as for an application, the equation waits even over a pattern:
   Agda postpones an application whose function type is a metavariable
   until something else determines that type, and refines the type of a
   lambda at once. *)
let refine_to_function ?(guard = false) e ctx token binder type_ =
  let core = e.Session.core in
  match Core.force core type_ with
  | Core.VFlex (_, spine)
    when List.for_all
           (function Core.EApp _ -> true | Core.EProj _ -> false)
           spine ->
      let arguments level =
        List.rev_map
          (function
            | Core.EApp value ->
                let value = Core.force_operand e.Session.core value in
                Core.quote core level value
            | Core.EProj _ ->
                raise (Core.Internal "projection in a metavariable spine"))
          spine
      in
      let apply meta level =
        List.fold_left
          (fun fn argument -> Core.App (fn, argument))
          (Core.Meta meta) (arguments level)
      in
      (* Over a spine of distinct variables the new metavariables take the
         same spine. Over another spine they could never be solved from it,
         so they range over the context instead. *)
      let pattern =
        let rec distinct seen = function
          | [] -> true
          | Core.EApp value :: rest -> (
              let value = Core.force_operand e.Session.core value in
              match Core.force core value with
              | Core.VRigid (level, []) when not (List.mem level seen) ->
                  distinct (level :: seen) rest
              | _ -> false)
          | Core.EProj _ :: _ -> false
        in
        distinct [] spine
      in
      let domain, codomain =
        if pattern then
          ( Core.eval core ctx.Context.env
              (apply (Core.fresh_meta core) ctx.level),
            Core.App (apply (Core.fresh_meta core) (ctx.level + 1), Core.Var 0)
          )
        else
          let domain = Core.eval core ctx.env (Session.fresh_meta e ctx) in
          (domain, Session.fresh_meta e (Session.bind e ctx "" binder domain))
      in
      let function_type =
        Core.VPi (binder, domain, { Core.env = ctx.env; Core.body = codomain })
      in
      if guard then (
        Core.set_origin core token;
        Core.postpone_guarded core ctx.level type_ function_type)
      else Session.unify e ctx token type_ function_type;
      Some
        (match Core.force core type_ with
        | Core.VPi _ as solved -> solved
        | _ -> function_type)
  | _ -> None
