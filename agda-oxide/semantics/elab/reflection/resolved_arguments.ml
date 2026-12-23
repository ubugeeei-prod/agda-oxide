(* The reflected syntax of an instance that a tactic takes as an operand. *)

module Values = Reflection_values

(* Reading back an instance can collapse [suc zero] and [1] into
   the same number. Hide the entire reflected [Term] for each such
   literal. The interpreter can unquote the closed natural at its
   checked type, but cannot distinguish the two spellings. *)
let withhold_numbers (r : Tc_run.t) ctx source =
  let e = r.e and kit = r.kit in
  let natural = lazy (Term.VDef (Values.need e r.token "NATURAL", [])) in
  let rec visit term =
    Term.tick e.core;
    match term with
    | Term.App
        ( Term.Con lit,
          Term.App
            (Term.Con nat, Term.Lit ((Term.Nat _ | Term.Wide_nat _) as number))
        )
      when lit = kit.lit && nat = kit.literal_nat ->
        Session.quote e ctx (Tc_run.withhold r ctx (Term.VLit number) natural)
    | Term.App (head, argument) ->
        let depth = Term.depth e.core in
        Term.enter e.core;
        let result = Term.App (visit head, visit argument) in
        Term.restore_depth e.core depth;
        result
    | _ -> term
  in
  visit source

let reflect (r : Tc_run.t) ctx kit source expected =
  Quotation.reflect_tc_term ~operand:true r.e ctx kit source (lazy expected)

(* A checked instance can contain a lambda with an opaque body. Expose
   the binder, but only replay the body under that same telescope. *)
let opaque_lambda (r : Tc_run.t) (ctx : Session.ctx) (kit : Quotation.kit)
    source domain =
  let e = r.e in
  let core = e.core in
  match (source, Eval.force core domain) with
  | Term.Lam (written, body), Term.VPi (binder, input, result)
    when (not (binder.erased || binder.irrelevant))
         && (not (Quotation.contains_stand_in core body))
         && not (Instances.exists_meta (fun _ -> true) body) ->
      let binder = { binder with Term.name = written.name } in
      let scope = Session.bind e ctx binder.name binder input in
      let value = Session.eval e scope body in
      let codomain =
        lazy (Eval.instantiate core result (Term.VRigid (ctx.level, [])))
      in
      let opaque =
        Tc_run.withhold_as (Tc_run.Instance_body scope) r scope value codomain
      in
      Some
        (Quotation.construct kit.lam
           [
             Term.Con (Quotation.visibility kit binder.visibility);
             Quotation.abstraction kit binder (Session.quote e scope opaque);
           ])
  | _ -> None

(* The arguments of a head of type [type_], unless one has no syntax. *)
let arguments (r : Tc_run.t) ctx kit type_ arguments =
  let e = r.e in
  let core = e.core in
  let argument source domain =
    match reflect r ctx kit source domain with
    | Some _ as term -> term
    | None -> opaque_lambda r ctx kit source domain
  in
  let rec visit shown type_ = function
    | [] -> Some (List.rev shown)
    | source :: rest -> (
        Term.tick core;
        match Eval.force core type_ with
        | Term.VPi (binder, domain, next) ->
            Option.bind (argument source domain) (fun term ->
                visit
                  (Quotation.arg kit binder term :: shown)
                  (Eval.instantiate core next (Session.eval e ctx source))
                  rest)
        | _ -> None)
  in
  visit [] type_ arguments

let instance_term (r : Tc_run.t) (ctx : Session.ctx) kit term type_ =
  let e = r.e in
  match reflect r ctx kit term type_ with
  | Some _ as found -> found
  | None -> (
      match Term.spine_view [] term with
      | Term.Def id, operands
        when id >= 0 && Tc_run.at_origin r ctx && Tc_run.plain_numbering r
             && (not (Session.Ids.mem e.session.fields id))
             && Quotation.free_parameters e kit id = 0 ->
          let signature = (Term.global e.core id).type_value in
          if Option.is_none (reflect r ctx kit (Term.Def id) signature) then
            None
          else
            arguments r ctx kit signature operands
            |> Option.map (fun shown ->
                   Quotation.construct kit.def
                     [
                       Term.Lit (Term.Name (Term.Defined_name id));
                       Quotation.list kit shown;
                     ])
      | _ -> None)
