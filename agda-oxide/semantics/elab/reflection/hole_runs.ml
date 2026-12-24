(* Running a tactic on a hole, and what a run of the interpreter starts from. *)

module Values = Reflection_values

let start e ctx token : Tc_run.t =
  let unit_type = Values.need e token "UNIT" in
  {
    e;
    token;
    kit = Quotation.kit e token ~outer:ctx.Context.level;
    holes = ref (Session.Generated.of_list []);
    queried = ref (-1, None);
    typed = ref [];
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

(* Agda's [isDefined] for each name the declaration told. *)
let check_generated ({ e; token; _ } as r : Tc_run.t)
    (generation : Tc_run.generation) =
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

(* Checking the solution of a hole against its type again would compute the
   call that the tactic built. Drop the obligation of a hole that [unify]
   filled with a checked call, unless a part of the call is still open or the
   obligation asks for more than the type. *)
let discharge_typed (r : Tc_run.t) =
  let e = r.e in
  let core = e.core in
  let holds (meta, solution, first, limit) (goal : Session.obligation) =
    (match goal.obligation_meta with
    | Term.VFlex (id, _) -> id = meta
    | _ -> false)
    && (match core.metas.(meta).Term.solution with
       | Some current -> current == solution
       | None -> false)
    && (not (goal.obligation_binder || goal.obligation_irrelevant))
    && (not (Metas.needs_erasure_check goal))
    && not (Metas.has_open_meta e first limit)
  in
  let is_open goal =
    Term.tick core;
    not (List.exists (fun typed -> holds typed goal) !(r.typed))
  in
  if
    !(r.typed) <> []
    && Option.is_none core.solution_trail
    && not (Options.cumulativity e.options)
  then e.obligations <- List.filter is_open e.obligations

(* Agda's [unquoteTactic]: run [tactic] on [hole], a new metavariable of
   [type_] applied to the context, reflected as [meta x []]. *)
let execute_on_hole ~omitted ~result (r : Tc_run.t) ctx (tactic @ local) hole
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
      then Waiting_instances.resume r ctx result hole (tactic reflected)
      else None
    in
    capture_operands e (fun () ->
        match resumed with
        | Some (source, rest) ->
            ignore (Tc_interpreter.proceed r ctx source rest)
        | None -> ignore (Tc_interpreter.run r ctx (tactic reflected) Done));
    discharge_typed r;
    if Lazy.is_val r.generation then check_generated r (Lazy.force r.generation)
  in
  let generated = e.Session.generated in
  Fun.protect
    ~finally:(fun () -> e.generated <- generated)
    (fun () ->
      try execute () with
      | Tc_run.Failed message -> Session.fail e r.token message
      | Tc_run.Commit_after_definition ->
          Session.fail e r.token Tc_run.commit_error) [@nontail]

let run_on_hole r ctx (tactic @ local) hole type_ =
  execute_on_hole ~omitted:false ~result:None r ctx tactic hole type_ [@nontail]

(* The tactic of an omitted argument. *)
let run_tactic ~result e ctx token tactic hole type_ =
  execute_on_hole ~omitted:true ~result (start e ctx token) ctx
    (Eval.apply e.Session.core tactic)
    hole type_
