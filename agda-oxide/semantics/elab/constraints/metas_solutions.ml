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

(* Only specialize a known carrier. A family whose sort or head is
   still being inferred needs the general body before restriction. *)
let rigid_carrier core closure =
  let body = Eval.instantiate core closure (Term.VDef (Term.erased, [])) in
  match Eval.force core body with
  | Term.VDef _ | Term.VRigid _ -> true
  | _ -> false

(* Make the type of a solution agree with the type its position demands.
   A solution that is a function has no type to read off, but against a
   function type its body can be examined under the bound variable: that is
   how [λ x → B x] tells the level of [B]. [false] when nothing could be
   read. *)
let rec conform ?(owner = -1) ?(unused_domain_sort = false) e ctx token solution
    expected =
  match Eval.force e.Session.core solution with
  | Term.VLam _ as solution -> (
      match Eval.force e.core expected with
      | Term.VPi (binder, domain, closure)
        when binder.Term.irrelevant && e.core.faces.is_one >= 0
             && Option.is_some (Unify.is_one_type e.core domain)
             && rigid_carrier e.core closure ->
          (* A solution taken from a subtype can be well typed only where
             its face holds. Specialize both the body and its expected
             type, just as conversion specializes partial elements. *)
          let face = Option.get (Unify.is_one_type e.core domain) in
          let proof = Term.VDef (Term.erased, []) in
          let endpoints = e.core.faces.endpoints in
          let maps =
            Option.value ~default:[ [] ] (Unify.face_maps e.core face)
          in
          List.fold_left
            (fun checked map ->
              let restricted =
                List.fold_left
                  (fun ctx (slot, positive) ->
                    let point =
                      if positive then endpoints.Term.one else endpoints.zero
                    in
                    Session.refine e ctx ~flexible:slot slot
                      (Term.VDef (point, [])))
                  ctx map
              in
              conform e restricted token
                (Session.refresh e restricted
                   (Eval.apply e.core solution proof))
                (Session.refresh e restricted
                   (Eval.instantiate e.core closure proof))
              && checked)
            true maps
      | Term.VPi (binder, domain, closure) ->
          let variable = Term.VRigid (ctx.Context.level, []) in
          conform ~owner e
            (Session.bind e ctx "" binder domain)
            token
            (Eval.apply e.core solution variable)
            (Eval.instantiate e.core closure variable)
      (* An inferred path lambda can fix omitted endpoints, even when its
         original equation only exposed a face of the surrounding square. *)
      | expected -> (
          match Session.path_type e expected with
          | Some (_, _, left, right) ->
              let ends = e.core.faces.endpoints in
              if ends.zero >= 0 && ends.one >= 0 then (
                let check point endpoint =
                  Session.unify e ctx token
                    (Eval.apply e.core solution (Term.VDef (point, [])))
                    endpoint
                in
                check ends.zero left;
                check ends.one right;
                true)
              else false
          | None -> false))
  | Term.VFlex (found, _) as value
    when Metas_checks.solve_pruned_body e ctx owner found value expected ->
      true
  | _ when Option.is_some (Sizes.size_type e expected) ->
      (* A size has a size type; the bound of [Size< u] is a size
         constraint ([Sizes.bounded_meta]). *)
      true
  | solution -> (
      match Session.type_of e ctx solution with
      (* Agda never compares a solution's type. A stuck one could fix an
         open type at a non-pattern instance, such as ?n i0. Wait. *)
      | Some inferred
        when match (Eval.force e.core expected, Eval.force e.core inferred) with
             | Term.VFlex (meta, _), Term.VBlocked (_, _, blocker) ->
                 blocker <> Term.rigid && not (Term.meta_solved e.core meta)
             | _ -> false ->
          false
      | Some inferred ->
          (* Only an omitted domain in a discarded signature sort owns
             this fresh level. A Setω solution has no finite level to
             infer. Close the unused placeholder without equating the
             domain's actual sort with a finite universe. *)
          (match (inferred, expected) with
          | ( Term.VSort (Term.VUniverse actual),
              Term.VSort (Term.VUniverse target) )
            when owner >= 0 && e.core.postponed <> []
                 && not (Options.cumulativity e.options) ->
              Metas_universes.infer e.core ctx.level actual target;
              Session.unify e ctx token inferred expected
          | ( Term.VSort (Term.VOmega _),
              Term.VSort (Term.VUniverse (Term.VFlex (meta, _) as level)) )
            when unused_domain_sort && not (Term.meta_solved e.core meta) ->
              Session.unify e ctx token level Term.zero_level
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
   implicit argument. Expanding it would leave unrelated field metas. The
   goal of an editor check is frozen: no equation solves it, so expanding
   it too would only leave its field metas unsolved. *)
let expand_eta ?(applied = false) e meta obligation =
  let ctx = obligation.Session.obligation_ctx in
  let token = obligation.obligation_token in
  let eta_record type_ =
    match Eval.force e.Session.core type_ with
    | Term.VDef (data, spine) -> (
        match Session.datatype_of e data with
        | Some
            ({ Term.record = true; Term.eta = true; Term.defined = true; _ } as
             info) ->
            Some (info, spine)
        | _ -> None)
    | _ -> None
  in
  (* The record's constructor applied to a fresh metavariable per field. *)
  let record_value inner (info : Term.datatype) spine =
    Term.tick e.core;
    let constructor = info.constructors.(0) in
    let type_ =
      ref
        (List.fold_left (Session.instantiate_pi e)
           (Term.global e.core constructor).Term.type_value
           (Context.take info.parameters (Session.arguments_of_spine e spine)))
    in
    let term = ref (Term.Con constructor) in
    for _ = 1 to (Session.constructor_of e constructor).Term.fields do
      match Eval.force e.core !type_ with
      | Term.VPi (binder, domain, closure) ->
          let field =
            let erased =
              binder.Term.erased
              || obligation.obligation_mode = Session.Compile_time
            in
            if binder.irrelevant then
              irrelevant_meta e inner token ~erased domain
            else
              Session.erased_position e erased (fun () ->
                  typed_meta e inner token domain)
          in
          term := Term.App (!term, field);
          type_ := Eval.instantiate e.core closure (Session.eval e inner field)
      | _ -> raise (Term.Internal "record constructor arity")
    done;
    !term
  in
  let first = Term.meta_count e.core in
  (* The field metavariables stand in for [meta]: the declaration that owns
     [meta] owns them too. *)
  let equate solution =
    let depth = Term.depth e.core in
    (try
       Unify.equate e.core ctx.Context.level obligation.obligation_meta
         (Session.eval e ctx solution)
     with Term.Mismatch -> Term.restore_depth e.core depth);
    Term.adopt_metas e.core ~first meta
  in
  (* A function into an eta record is a function to the constructor applied
     to fields that are functions of the same arguments. Upstream expands a
     metavariable of type [Δ → R] in this way only once an equation projects
     it, as [?f x .π = t] does. A retained application can also request
     the first binder before comparison exposes such a projection. *)
  let rec function_value inner binders type_ =
    match Eval.force e.core type_ with
    | Term.VPi _ when applied && binders <> [] -> None
    | Term.VPi (binder, domain, closure) ->
        let variable = Term.VRigid (inner.Context.level, []) in
        function_value
          (Session.bind e inner binder.Term.name binder domain)
          (binder :: binders)
          (Eval.instantiate e.core closure variable)
    | result -> (
        match eta_record result with
        | Some (info, spine) ->
            let body = record_value inner info spine in
            Some
              (List.fold_left
                 (fun body binder -> Term.Lam (binder, body))
                 body binders)
        | None -> None)
  in
  if
    not
      (Session.Ids.mem e.session.kept_types meta || Term.meta_frozen e.core meta)
  then
    match Eval.force e.core obligation.obligation_type with
    | Term.VDef _ as type_ -> (
        match eta_record type_ with
        | Some (r, _) when Metas_checks.solve_unit e meta r obligation -> ()
        | Some (info, spine) -> equate (record_value ctx info spine)
        | None -> ())
    | Term.VPi _ as type_ -> (
        match Unify.singleton_term e.core ctx.level type_ with
        | Some solution -> equate solution
        | None when applied || Metas_checks.projected e meta -> (
            match function_value ctx [] type_ with
            | Some solution -> equate solution
            | None -> ())
        | None -> ())
    | _ -> ()

(* Use the application's own typed obligation. Only expand an explicit
   unary function into an eta record. Ordinary settling still checks
   each field and the complete comparison remains with the caller. *)
let expand_applied_function e token fn =
  let rec find = function
    | [] -> ()
    | obligation :: rest -> (
        Term.tick e.Session.core;
        match
          (obligation.Session.obligation_meta, obligation.obligation_type)
        with
        | Term.VFlex (meta, _), Term.VPi (binder, _, _)
          when meta = fn
               && obligation.obligation_token = token
               && binder.Term.visibility = Term.Explicit
               && not (binder.irrelevant || binder.erased) ->
            expand_eta ~applied:true e meta obligation
        | _ -> find rest)
  in
  if not (Term.meta_solved e.Session.core fn) then find e.obligations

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
let adopt_record_fields (e : Session.state) ~checked ~covered obligation
    solution =
  let added = ref false in
  let known meta = Hashtbl.mem covered meta in
  let rec adopt path mode value expected =
    Term.tick e.core;
    match (Eval.force e.core value, Eval.force e.core expected) with
    | Term.VFlex (meta, _), _ when not (known meta) ->
        let adopted =
          {
            obligation with
            Session.obligation_meta = value;
            Session.obligation_mode = mode;
            Session.obligation_unused_sort = false;
            Session.obligation_type = expected;
          }
        in
        Hashtbl.replace covered meta adopted;
        e.obligations <- adopted :: e.obligations;
        added := true
    | Term.VCon (constructor, fields), Term.VDef (data, spine)
      when (Session.constructor_of e constructor).Term.datatype = data -> (
        match Session.datatype_of e data with
        | Some ({ Term.defined = true; _ } as info)
          when (info.record && info.eta)
               || (not info.record) && info.indices = 0
                  && Metas_checks.untyped_field e covered value ->
            let type_ =
              ref
                (List.fold_left (Session.instantiate_pi e)
                   (Term.global e.core constructor).Term.type_value
                   (Context.take info.Term.parameters
                      (Session.arguments_of_spine e spine)))
            in
            List.iteri
              (fun index field ->
                match Eval.force e.core !type_ with
                | Term.VPi (binder, domain, closure) ->
                    (* As for direct eta expansion, erased fields and
                       their descendants are checked at compile time. *)
                    let mode =
                      if binder.erased then Session.Compile_time else mode
                    in
                    if
                      info.record
                      || Metas_checks.untyped_field e covered field
                         &&
                         match Eval.force e.core field with
                         | Term.VFlex (meta, _) -> (
                             match Eval.force e.core domain with
                             | Term.VPi _ -> true
                             | _ -> Metas_checks.projected e meta)
                         | Term.VCon _ -> true
                         | _ -> false
                    then
                      adopt
                        (Metas_checks.field_path path index)
                        mode field domain;
                    type_ := Eval.instantiate e.core closure field
                | _ -> raise (Term.Internal "record constructor arity"))
              (Eval.rev_values e.core fields [])
        | _ -> ())
    | Term.VFlex (meta, _), _ -> (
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
               Term.equal_terms
                 (Eval.quote e.core level value)
                 (Eval.quote e.core level other.obligation_meta) ->
            Session.unify e obligation.obligation_ctx
              obligation.obligation_token other.obligation_type expected
        | _ -> ())
    | Term.VCon _, _ -> ()
    | _ ->
        (* A pattern variable stood for this part, so its type was never
           compared with the field's: that fixes levels such as the [l] of
           [Set l] in [Sets]. *)
        checked obligation path value expected
  in
  (match Eval.force e.core solution with
  | Term.VCon _ ->
      adopt 1 obligation.obligation_mode solution obligation.obligation_type
  | _ -> ());
  !added

let pruned_unit = Metas_checks.pruned_unit
let solution_has_meta = Metas_checks.solution_has_meta

(* A local sealed signature may reuse an inferred carrier from an
   enclosing declaration. If that carrier is still open, its ordinary
   type check cannot yet read back the sort. The enclosing obligation
   already records the universe. Share it only for equal types in the
   same environment, keeping both obligations for the eventual solution. *)
let inherit_local_levels (e : Session.state) mark =
  let st = e.core in
  let rec find ctx solution level budget = function
    | [] -> ()
    | _ when budget = 0 -> ()
    | other :: rest ->
        Term.tick st;
        let outer = other.Session.obligation_ctx in
        let distance = ctx.Context.level - outer.level in
        let found =
          match (other.obligation_meta, other.obligation_type) with
          | Term.VFlex (id, _), expected
            when id < mark && distance >= 0 && distance <= 16
                 && Context.drop distance ctx.env == outer.env
                 && Context.drop distance ctx.types == outer.types -> (
              match expected with
              | Term.VSort (Term.VUniverse known) ->
                  Unify.convertible st ctx.level solution other.obligation_meta
                  && Unify.try_equate st ctx.level level known
              | Term.VPi _ when Term.meta_solved st id ->
                  Metas_checks.family_level e ctx solution level
                    other.obligation_meta expected
              | _ -> false)
          | _ -> false
        in
        if not found then find ctx solution level (budget - 1) rest
  in
  let rec inspect budget = function
    | [] -> ()
    | _ when budget = 0 -> ()
    | o :: rest ->
        Term.tick st;
        (match (o.Session.obligation_meta, o.obligation_type) with
        | Term.VFlex (id, _), Term.VSort (Term.VUniverse level)
          when id >= mark && Term.meta_solved st id -> (
            match Eval.force st level with
            | Term.VFlex (fresh, _) when fresh >= mark ->
                find o.obligation_ctx o.obligation_meta level 64 e.obligations
            | _ -> ())
        | _ -> ());
        inspect (budget - 1) rest
  in
  if
    e.defer_local_types
    && (not (Options.cumulativity e.options))
    && st.operand_capture = None
    && (not (Eval.rewriting_active st))
    && Metas_checks.has_open_meta e mark (Term.meta_count st)
  then inspect 64 e.obligations

let settle_obligations (e : Session.state) =
  let checked =
    Metas_checks.field_checks e.core (fun obligation value expected ->
        conform e obligation.Session.obligation_ctx obligation.obligation_token
          value expected)
  in
  let closed =
    Metas_checks.closed_store e.core (Session.Ids.mem e.session.kept_types)
  in
  let progress = ref true in
  while !progress do
    let adopted = ref false in
    let solved = Term.solved_count e.Session.core in
    let pending = List.rev e.obligations in
    (* The unsolved metavariables that an obligation already covers. *)
    let covered = Hashtbl.create 16 in
    List.iter
      (fun obligation ->
        match obligation.Session.obligation_meta with
        | Term.VFlex (id, spine)
          when e.core.call_inference = Term.Lossy
               && e.core.operand_capture = None
               && Term.meta_solved e.core id
               && (not (Eval.rewriting_active e.core))
               && Metas_checks.rigid_solution e.core id spine ->
            ()
        | value -> (
            match Eval.force e.core value with
            | Term.VFlex (meta, _) -> Hashtbl.replace covered meta obligation
            | _ -> ()))
      pending;
    e.obligations <- [];
    List.iter
      (fun obligation ->
        match
          ( Eval.force e.core obligation.Session.obligation_meta,
            obligation.obligation_meta )
        with
        | Term.VFlex (found, _), Term.VFlex (original, _)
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
            (* Likewise [Level : LevelUniv] under --level-universe, when
               only a clause body fixes the binder's type. *)
            let interval =
              obligation.obligation_binder
              && (Options.cubical e.options <> `None || e.core.level_universe)
              &&
              match
                (Eval.force e.core solution, obligation.obligation_type)
              with
              | Term.VDef (id, []), Term.VSort (Term.VUniverse level)
                when (e.core.level_universe && id = Term.level_type)
                     || Options.cubical e.options <> `None
                        && (Term.global e.core id).Term.definition
                           = Term.Primitive Term.Interval_type -> (
                  try
                    Unify.equate e.core obligation.obligation_ctx.level level
                      Term.zero_level;
                    true
                  with Term.Mismatch -> false)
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
                      ~owner:
                        (match obligation.obligation_meta with
                        | Term.VFlex (id, _) -> id
                        | _ -> -1)
                      ~unused_domain_sort:obligation.obligation_unused_sort e
                      obligation.obligation_ctx obligation.obligation_token
                      solution obligation.obligation_type))
                (* Not readable yet when the solution still has unsolved
                   parts, or when it is a function type whose sort waits
                   for the level of a variable's type, as the [B → A] of
                   [∀ {A} (f : B → A) → ! ≡ f] does until [!] fixes [A] in
                   [Set]. Try again after more is known: Agda compares the
                   sort of such a solution when it solves the type. *)
                && ((not (closed ()))
                    && Metas_checks.may_refine_solution e solution
                    && Metas_checks.retry_solution e
                         obligation.obligation_ctx.level solution
                   ||
                   match Eval.force e.core solution with
                   | Term.VPi _ -> true
                   | _ -> false)
                || waiting_for_erasure
              then e.obligations <- obligation :: e.obligations;
              if adopt_record_fields e ~checked ~covered obligation solution
              then adopted := true)
      pending;
    progress :=
      (Term.solved_count e.core <> solved || !adopted) && e.obligations <> []
  done

(* Indexing, checking and adopting obligations repeatedly open the
   same solutions. Definitions are fixed here. Each assignment ends
   reuse under the entry stamp. *)
let settle e =
  if e.Session.core.call_inference = Term.Lossy && e.obligations <> [] then
    Eval.with_record_lines e.core (fun () -> settle_obligations e)
  else settle_obligations e

(* Expand the unsolved metavariables of a record type with eta that
   [left] or [right] projects, as Agda does when it compares a projection
   of one: [_ls .fst] against [ls .snd .fst] solves the field once [_ls] is
   a pair. [true] when one was expanded. *)
let expand_projected e ctx left right =
  let projected = ref [] in
  let rec visit = function
    | Term.Proj (record, _, _) ->
        (match fst (Term.spine_view [] record) with
        | Term.Meta meta when not (List.mem meta !projected) ->
            projected := meta :: !projected
        | _ -> ());
        visit record
    | Term.App (fn, argument) | Term.Pi (_, fn, argument) ->
        visit fn;
        visit argument
    | Term.Lam (_, body)
    | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body)
      ->
        visit body
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _ | Term.Meta _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        ()
  in
  visit (Eval.quote e.Session.core ctx.Context.level left);
  visit (Eval.quote e.core ctx.level right);
  match !projected with
  | [] -> false
  | metas ->
      let solved = Term.solved_count e.core in
      List.iter
        (fun obligation ->
          match
            ( Eval.force e.core obligation.Session.obligation_meta,
              obligation.obligation_meta )
          with
          | Term.VFlex (found, _), Term.VFlex (original, _)
            when Int.equal found original && List.mem found metas ->
              expand_eta e found obligation
          | _ -> ())
        e.obligations;
      Term.solved_count e.core <> solved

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
    match Eval.force core level with
    | Term.VLevel (_, atoms) ->
        List.exists
          (fun (atom, _) ->
            Term.tick core;
            match atom with
            | Term.VRigid (slot, []) -> slot = ctx.level
            | _ -> false)
          atoms
    | _ -> false
  in
  let codomain =
    match codomain with
    | (Term.VUniverse level | Term.VProposition level)
      when Session.open_codomain_level e ctx codomain
           && not (rigid_summand level) -> (
        let outer = fresh_universe_level e ctx in
        (* The outer level replaces the codomain's. When that is the level
           of a sort left to be inferred, so is the outer one. *)
        (match (Eval.force core level, outer) with
        | Term.VFlex (meta, _), Term.VFlex (replacement, _)
          when Sizes.is_open_sort e meta ->
            Session.Ids.replace e.session.open_sorts replacement ()
        | _ -> ());
        (* The whole join is equated with the outer level as before. The
           result still shows its rigid summands, such as the successor of
           an outer level, which enclosing binders may need to reach Setω. *)
        let result =
          match Eval.force core level with
          | Term.VLevel (constant, atoms)
            when List.exists
                   (fun (atom, _) ->
                     match atom with Term.VFlex _ -> false | _ -> true)
                   atoms ->
              let fixed =
                List.filter
                  (fun (atom, _) ->
                    match atom with Term.VFlex _ -> false | _ -> true)
                  atoms
              in
              Eval.level_maximum core (Term.VLevel (constant, fixed)) outer
          | _ -> outer
        in
        let depth = Term.depth core in
        match Unify.equate core (ctx.level + 1) level outer with
        | () -> (
            match codomain with
            | Term.VProposition _ -> Term.VProposition result
            | _ -> Term.VUniverse result)
        | exception Term.Mismatch ->
            Term.restore_depth core depth;
            codomain)
    | codomain -> codomain
  in
  Unify.pi_sort core ctx.level domain codomain

(* The sort of a signature is unused. Its level can depend on any argument,
   including the index of a type family. Leave that level unconstrained. *)
let function_sort_error e ctx domain codomain =
  Printf.sprintf "funSort %s %s is not a valid sort"
    (Session.show e ctx (Term.VSort domain))
    (Session.show e ctx (Term.VSort codomain))

let function_sort e ctx token domain codomain =
  if e.Session.sorts_unused && not e.core.level_universe then Term.VOmega 0
  else
    try
      if e.sorts_unused then
        Unify.pi_sort e.core ctx.Context.level domain codomain
      else used_function_sort e ctx domain codomain
    with Term.Invalid_function_sort ->
      Session.fail e token (function_sort_error e ctx domain codomain)
