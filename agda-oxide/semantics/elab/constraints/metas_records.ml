module CheckedFields = Metas_checked_fields

(* The record of a type with eta-equality, and the type's arguments. *)
let eta_record e type_ =
  match Eval.force e.Session.core type_ with
  | Term.VDef (data, spine) -> (
      match Session.datatype_of e data with
      | Some
          ({ Term.record = true; Term.eta = true; Term.defined = true; _ } as
           info) ->
          Some (info, spine)
      | _ -> None)
  | _ -> None

(* The type of a constructor at the parameters of its datatype [spine]. *)
let constructor_type e (info : Term.datatype) constructor spine =
  List.fold_left (Session.instantiate_pi e)
    (Term.global e.Session.core constructor).Term.type_value
    (Context.take info.parameters (Session.arguments_of_spine e spine))

(* The record's constructor applied to a fresh metavariable per field. *)
let record_value e obligation inner (info : Term.datatype) spine =
  let token = obligation.Session.obligation_token in
  Term.tick e.Session.core;
  let constructor = info.constructors.(0) in
  let fresh_field binder domain =
    let inner = Context.argument_scope binder inner in
    let erased =
      binder.Term.erased || obligation.obligation_mode = Session.Compile_time
    in
    if binder.irrelevant then
      Metas_creation.irrelevant_meta e inner token ~erased domain
    else
      Session.erased_position e erased (fun () ->
          Metas_creation.typed_meta e inner token domain)
  in
  let rec apply left term type_ =
    if left = 0 then term
    else
      match Eval.force e.core type_ with
      | Term.VPi (binder, domain, closure) ->
          let field = fresh_field binder domain in
          apply (left - 1)
            (Term.App (term, field))
            (Eval.instantiate e.core closure (Session.eval e inner field))
      | _ -> raise (Term.Internal "record constructor arity")
  in
  let type_ = constructor_type e info constructor spine in
  apply (Session.constructor_of e constructor).Term.fields
    (Term.Con constructor) type_

(* A function into an eta record is a function to the constructor applied
   to fields that are functions of the same arguments. Upstream expands a
   metavariable of type [Δ → R] in this way only once an equation projects
   it, as [?f x .π = t] does. A retained application can also request
   the first binder before comparison exposes such a projection. *)
let rec function_value ~applied e obligation inner binders type_ =
  match Eval.force e.Session.core type_ with
  | Term.VPi _ when applied && binders <> [] -> None
  | Term.VPi (binder, domain, closure) ->
      let variable = Term.VRigid (inner.Context.level, []) in
      function_value ~applied e obligation
        (Session.bind e inner binder.Term.name binder domain)
        (binder :: binders)
        (Eval.instantiate e.core closure variable)
  | result ->
      Option.map
        (fun (info, spine) ->
          List.fold_left
            (fun body binder -> Term.Lam (binder, body))
            (record_value e obligation inner info spine)
            binders)
        (eta_record e result)

(* A metavariable whose type is a record with eta-equality is the record's
   constructor applied to metavariables for its fields, since every value of
   the record is. For a record without fields that settles it, which is how
   [_ : ⊤] is known. A generalizable record instead stands for the whole
   implicit argument. Expanding it would leave unrelated field metas. The
   goal of an editor check is frozen: no equation solves it, so expanding
   it too would only leave its field metas unsolved. *)
let expand_eta ?(applied = false) e meta obligation =
  let core = e.Session.core and ctx = obligation.Session.obligation_ctx in
  let first = Term.meta_count core in
  (* The field metavariables stand in for [meta]: the declaration that owns
     [meta] owns them too. *)
  let equate solution =
    let depth = Term.depth core in
    (try
       Unify.equate core ctx.Context.level obligation.obligation_meta
         (Session.eval e ctx solution)
     with Term.Mismatch -> Term.restore_depth core depth);
    Term.adopt_metas core ~first meta
  in
  if
    not (Session.Ids.mem e.session.kept_types meta || Term.meta_frozen core meta)
  then
    match Eval.force core obligation.obligation_type with
    | Term.VDef _ as type_ -> (
        match eta_record e type_ with
        | Some (info, _) when Metas_units.solve_unit e meta info obligation ->
            ()
        | Some (info, spine) ->
            equate (record_value e obligation ctx info spine)
        | None -> ())
    | Term.VPi _ as type_ -> (
        match Unify.singleton_term core ctx.level type_ with
        | Some solution -> equate solution
        | None when applied || Metas_checks.projected e meta ->
            Option.iter equate
              (function_value ~applied e obligation ctx [] type_)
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

(* The fields of a solution that [adopt_fields] visits. *)
type adoption = {
  e : Session.state;
  obligation : Session.obligation;
  check_field : Session.obligation -> int -> Term.value -> Term.value -> unit;
  (* The unsolved metavariables that an obligation already covers. *)
  covered : (int, Session.obligation) Hashtbl.t;
  mutable added : bool;
}

let cover adoption meta mode value expected =
  let { e; obligation; covered; _ } = adoption in
  let adopted =
    {
      obligation with
      Session.obligation_meta = value;
      Session.obligation_mode = mode;
      Session.obligation_unused_sort = false;
      Session.obligation_field = Null;
      Session.obligation_type = expected;
    }
  in
  Hashtbl.replace covered meta adopted;
  e.obligations <- adopted :: e.obligations;
  adoption.added <- true

(* A metavariable with an obligation already has a type, such as
   the [Set a] of a generalized [A]. That obligation may come from
   an enclosing context, as a generalized variable's comes from
   outside the signature's binders: its type is still the type of
   the same metavariable application. *)
let compare_covered { e; obligation; covered; _ } meta value expected =
  let ctx = obligation.Session.obligation_ctx in
  let same_application other =
    Term.equal_terms
      (Eval.quote e.core ctx.level value)
      (Eval.quote e.core ctx.level other)
  in
  match Hashtbl.find_opt covered meta with
  | Some other
    when other.Session.obligation_ctx.level <= ctx.level
         && same_application other.obligation_meta ->
      Session.unify e ctx obligation.obligation_token other.obligation_type
        expected
  | _ -> ()

(* A field of a datatype that an inverted clause left without a type. *)
let is_untyped_field { e; covered; _ } field domain =
  Metas_checks.untyped_field e covered field
  &&
  match Eval.force e.core field with
  | Term.VFlex (meta, _) -> (
      match Eval.force e.core domain with
      | Term.VPi _ -> true
      | _ -> Metas_checks.projected e meta)
  | Term.VCon _ -> true
  | _ -> false

let rec adopt adoption path mode value expected =
  let { e; obligation; covered; _ } = adoption in
  Term.tick e.core;
  match (Eval.force e.core value, Eval.force e.core expected) with
  | Term.VFlex (meta, _), _ when not (Hashtbl.mem covered meta) ->
      cover adoption meta mode value expected
  | Term.VCon (constructor, fields), Term.VDef (data, spine)
    when (Session.constructor_of e constructor).Term.datatype = data -> (
      match Session.datatype_of e data with
      | Some ({ Term.defined = true; _ } as info)
        when (info.record && info.eta)
             || (not info.record) && info.indices = 0
                && Metas_checks.untyped_field e covered value ->
          adopt_constructor adoption path mode info
            (constructor_type e info constructor spine)
            fields
      | _ -> ())
  | Term.VFlex (meta, _), _ -> compare_covered adoption meta value expected
  | Term.VCon _, _ -> ()
  | _ ->
      (* A pattern variable stood for this part, so its type was never
         compared with the field's: that fixes levels such as the [l] of
         [Set l] in [Sets]. *)
      adoption.check_field obligation path value expected

and adopt_constructor adoption path mode info type_ fields =
  let core = adoption.e.core in
  let type_ = ref type_ in
  List.iteri
    (fun index field ->
      match Eval.force core !type_ with
      | Term.VPi (binder, domain, closure) ->
          (* As for direct eta expansion, erased fields and
             their descendants are checked at compile time. *)
          let mode = if binder.erased then Session.Compile_time else mode in
          if info.Term.record || is_untyped_field adoption field domain then
            adopt adoption
              (CheckedFields.field_path path index)
              mode field domain;
          type_ := Eval.instantiate core closure field
      | _ -> raise (Term.Internal "record constructor arity"))
    (Eval.rev_values core fields [])

(* Inverting a call through a clause ([Unify.invert_clause]) solves a
   metavariable with the clause's patterns, which hold fresh metavariables
   for the pattern variables. The core does not know their types. When such
   a solution is a constructor of a record with eta, its fields have the
   types of the constructor's telescope: give each unsolved field that no
   obligation covers its type, so that a field of a record type with eta,
   such as the [Lift ⊤] of [Sets zero] in [Data.Product.Nary], is expanded
   as Agda expands the metavariables it creates. Fields that are themselves
   such constructors are followed, and [check_field] compares the type of
   any other field with the field's type. [true] when one was added. *)
let adopt_fields (e : Session.state) ~check_field ~covered obligation solution =
  let adoption = { e; obligation; check_field; covered; added = false } in
  (match Eval.force e.core solution with
  | Term.VCon _ ->
      adopt adoption 1 obligation.obligation_mode solution
        obligation.obligation_type
  | _ -> ());
  adoption.added

(* The metavariables that a term projects. *)
let rec projected_metas found = function
  | Term.Proj (record, _, _) ->
      let found =
        match fst (Term.spine_view [] record) with
        | Term.Meta meta when not (List.mem meta found) -> meta :: found
        | _ -> found
      in
      projected_metas found record
  | Term.App (fn, argument) | Term.Pi (_, fn, argument) ->
      projected_metas (projected_metas found fn) argument
  | Term.Lam (_, body)
  | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body) ->
      projected_metas found body
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _ | Term.Meta _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      found

(* Expand the unsolved metavariables of a record type with eta that
   [left] or [right] projects, as Agda does when it compares a projection
   of one: [_ls .fst] against [ls .snd .fst] solves the field once [_ls] is
   a pair. [true] when one was expanded. *)
let expand_projected e ctx left right =
  let core = e.Session.core and level = ctx.Context.level in
  let found = projected_metas [] (Eval.quote core level left) in
  match projected_metas found (Eval.quote core level right) with
  | [] -> false
  | metas ->
      let solved = Term.solved_count core in
      List.iter
        (fun obligation ->
          match
            ( Eval.force core obligation.Session.obligation_meta,
              obligation.obligation_meta )
          with
          | Term.VFlex (found, _), Term.VFlex (original, _)
            when Int.equal found original && List.mem found metas ->
              expand_eta e found obligation
          | _ -> ())
        e.obligations;
      Term.solved_count core <> solved
