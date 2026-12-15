let ( irrelevant_meta,
      typed_meta,
      needs_erasure_check,
      check_solution_erasure,
      fresh_universe_level ) =
  Metas_checks.
    ( irrelevant_meta,
      typed_meta,
      needs_erasure_check,
      check_solution_erasure,
      fresh_universe_level )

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
                && check_solution_erasure e obligation solution
                   <> Metas_checks.Usable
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
