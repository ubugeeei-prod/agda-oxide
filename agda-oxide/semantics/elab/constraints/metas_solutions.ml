(* A sealed signature can reuse an open carrier's recorded universe
   when its sort cannot yet be read back. Require equal types in the
   same environment and keep both obligations for the final check. *)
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
                  Metas_families.family_level e ctx solution level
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
  then inspect 64 e.obligations;
  if not (Options.cumulativity e.options) then
    Metas_universes.sealed_arguments st mark

(* The unsolved metavariables that an obligation already covers. *)
let covered_metas (e : Session.state) pending =
  let covered = Hashtbl.create 16 in
  let cover obligation =
    match obligation.Session.obligation_meta with
    | Term.VFlex (id, spine)
      when Metas_rigid_solutions.rigid_for_index e.core id spine ->
        ()
    | value -> (
        match Eval.force e.core value with
        | Term.VFlex (meta, _) -> Hashtbl.replace covered meta obligation
        | _ -> ())
  in
  List.iter cover pending;
  covered

(* An unannotated binder of type [I] or [Level] contributed [Set ℓ] only to
   the function sort. The domain contributes zero, leaving the codomain's
   sort unchanged. *)
let settle_binder_sort (e : Session.state) obligation solution =
  let cubical = Options.cubical e.options <> `None in
  let is_interval id =
    cubical
    && (Term.global e.core id).Term.definition
       = Term.Primitive Term.Interval_type
  in
  obligation.Session.obligation_binder
  && (cubical || e.core.level_universe)
  &&
  match (Eval.force e.core solution, obligation.obligation_type) with
  | Term.VDef (id, []), Term.VSort (Term.VUniverse level)
    when (e.core.level_universe && id = Term.level_type) || is_interval id -> (
      try
        Unify.equate e.core obligation.obligation_ctx.level level
          Term.zero_level;
        true
      with Term.Mismatch -> false)
  | _ -> false

(* What the passes over the obligations of one settlement share. *)
type settlement = {
  check_field : Session.obligation -> int -> Term.value -> Term.value -> unit;
  is_closed : block:int -> Term.value -> bool;
}

let conform_solution e obligation solution =
  let owner =
    match obligation.Session.obligation_meta with
    | Term.VFlex (id, _) -> id
    | _ -> -1
  in
  Metas_conformance.conform ~owner
    ~unused_domain_sort:obligation.obligation_unused_sort e
    obligation.obligation_ctx obligation.obligation_token solution
    obligation.obligation_type

(* Whether a solution whose type could not be read may be readable later.
   It is not readable yet when it still has unsolved parts, or when it is a
   function type whose sort waits for the level of a variable's type, as the
   [B → A] of [∀ {A} (f : B → A) → ! ≡ f] does until [!] fixes [A] in
   [Set]. Try again after more is known: Agda compares the
   sort of such a solution when it solves the type. *)
let may_be_read_later settlement (e : Session.state) obligation solution =
  (not (settlement.is_closed ~block:e.unfolding.block solution))
  && Metas_checks.may_refine_solution e solution
  && Metas_readback.retry_solution e obligation.Session.obligation_ctx.level
       solution
  && not (Metas_readback.settled_pair e obligation solution)
  || match Eval.force e.core solution with Term.VPi _ -> true | _ -> false

(* Check a solution. [true] when that added obligations for its fields. *)
let settle_solution settlement ~covered (e : Session.state) obligation solution
    =
  (not (settle_binder_sort e obligation solution))
  &&
  let waiting_for_erasure =
    Metas_checks.needs_erasure_check obligation
    && Metas_checks.check_solution_erasure e obligation solution
       <> Metas_checks.Usable
  in
  if
    (not (conform_solution e obligation solution))
    && may_be_read_later settlement e obligation solution
    || waiting_for_erasure
  then e.obligations <- obligation :: e.obligations;
  Metas_records.adopt_fields e ~check_field:settlement.check_field ~covered
    obligation solution

(* One pass over the obligations, oldest first. [true] when it adopted a
   field. *)
let settle_pass settlement (e : Session.state) =
  let pending = List.rev e.obligations in
  let covered = covered_metas e pending in
  let adopted = ref false in
  let settle obligation =
    match
      ( Eval.force e.core obligation.Session.obligation_meta,
        obligation.obligation_meta )
    with
    | Term.VFlex (found, _), Term.VFlex (original, _)
      when Int.equal found original
           || Metas_units.pruned_unit e original found
                obligation.obligation_type ->
        Metas_records.expand_eta e found obligation;
        e.obligations <- obligation :: e.obligations
    | solution, _ ->
        if settle_solution settlement ~covered e obligation solution then
          adopted := true
  in
  e.obligations <- [];
  List.iter settle pending;
  !adopted

let settle_obligations (e : Session.state) =
  let reuse =
    if Metas_readback.ordinary_retries e then Metas_checked_fields.check_field
    else if e.core.call_inference = Term.Unique && e.core.faces.path < 0 then
      Metas_checked_fields.check_rigid_field
    else Metas_checked_fields.check_function_field
  in
  let settlement =
    {
      check_field =
        reuse e.core (fun obligation value expected ->
            Metas_conformance.conform e obligation.Session.obligation_ctx
              obligation.obligation_token value expected);
      is_closed =
        Metas_readback.closed_store e.core
          (Session.Ids.mem e.session.kept_types);
    }
  in
  let rec repeat () =
    let solved = Term.solved_count e.core in
    let adopted = settle_pass settlement e in
    if (Term.solved_count e.core <> solved || adopted) && e.obligations <> []
    then repeat ()
  in
  repeat ()

(* Indexing, checking and adopting obligations repeatedly open the
   same solutions. Definitions are fixed here. Each assignment ends
   reuse under the entry stamp. *)
let settle e =
  if e.Session.core.call_inference = Term.Lossy && e.obligations <> [] then
    Eval.with_record_lines e.core (fun () -> settle_obligations e)
  else settle_obligations e
