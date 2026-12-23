(* Running a tactic on a hole, and what a run of the interpreter starts from. *)

module Values = Reflection_values

let start e ctx token : Values.run =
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

let check_generated ({ e; token; _ } as r : Values.run)
    (generation : Values.generation) =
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

(* What an operation of the TC monad is, with its arguments. *)
let operation (r : Values.run) value =
  let core = r.e.core in
  Term.tick core;
  match Eval.force core value with
  | Term.VDef (id, spine) ->
      (List.assoc_opt id r.operations, Values.arguments r spine)
  | _ -> (None, [])

(* Whether [value] is the blocker [blockerMeta] of [meta]. *)
let is_blocker (r : Values.run) value meta =
  match value with
  | Term.VCon (id, [ arg ]) when Some id = Session.builtin r.e "AGDABLOCKERMETA"
    -> (
      match Eval.force_operand r.e.core arg with
      | Term.VLit (Term.Metavariable id) -> id = meta
      | _ -> false)
  | _ -> false

(* Keep other instance goals pending. A second binder tactic may itself
   need to see an unsolved instance. Retain the recorded terms of nested
   witnesses, including their hidden lambda binders. *)
let quoted_instance (r : Values.run) (ctx : Context.t) first_meta m spine
    instance ty =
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
let waiting_instance (r : Values.run) ctx result hole computation =
  let e = r.e in
  let core = e.core in
  let waits next m =
    let meta = Term.Lit (Term.Metavariable m) in
    let reflected =
      Session.eval e ctx
        (Quotation.construct r.kit.meta [ meta; Term.Def Term.erased ])
    in
    match operation r (Eval.apply core next reflected) with
    | Some "AGDATCMBLOCK", [ _; _; blocker ] ->
        is_blocker r (Eval.force core blocker) m
    | _ -> false
  in
  let rec prefix fuel (continuations : Reflection_declarations.continuation)
      value =
    match (operation r value, continuations) with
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
let execute_on_hole ~omitted ~result (r : Values.run) ctx (tactic @ local) hole
    type_ =
  let e = r.e in
  let reflected = Reflection_holes.reflect_hole r ctx hole type_ in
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
