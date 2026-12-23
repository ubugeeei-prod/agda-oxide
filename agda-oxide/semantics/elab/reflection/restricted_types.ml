(* Types that are shown while some definitions must not be unfolded. *)

module Values = Reflection_values

(* A path type, shown without reducing its family. *)
let path_type (r : Tc_run.t) ctx term type_ =
  let e = r.e in
  let term = Quotation.path_domain ~builtin:true e ctx term in
  match Term.spine_view [] term with
  | Term.Def id, [ _; _; _; _ ] when Session.builtin e "PATHP" = Some id ->
      Option.map (Session.eval e ctx)
        (Quotation.reflect_tc_term ~operand:true e ctx r.kit term type_)
  | _ -> None

(* The sort of the family [id] at its written arguments. Reading back the
   reduced goal loses the checked sort if those arguments are still open. *)
let applied_sort (r : Tc_run.t) ctx id arguments fallback =
  let core = r.e.core in
  let rec apply type_ arguments =
    Term.tick core;
    match (Eval.force core type_, arguments) with
    | Term.VPi (_, _, body), argument :: rest ->
        apply (Eval.instantiate core body (Session.eval r.e ctx argument)) rest
    | (Term.VSort _ as result), [] -> result
    | _ -> Lazy.force fallback
  in
  apply (Term.global core id).type_value arguments

(* Keep syntax for the excluded head in its original context. *)
let partial_type (r : Tc_run.t) ctx written type_ sort =
  let e = r.e in
  let keep sort (id, term) =
    Session.quote e ctx
      (Tc_run.withhold_as
         (Tc_run.Restricted_application (id, term))
         r ctx type_ sort)
  in
  match (r.excluded, Term.spine_view [] written) with
  | Tc_run.Functions ids, (Term.Pi (_, _, body), []) when Tc_run.at_origin r ctx
    ->
      Option.map (keep sort)
        (Restricted_clauses.open_product r ctx ids written body sort)
  | Tc_run.Functions ids, (Term.Def id, arguments)
    when List.mem id ids && Tc_run.at_origin r ctx ->
      let sort = lazy (applied_sort r ctx id arguments sort) in
      let withhold value domain =
        Session.quote e ctx (Tc_run.withhold r ctx value (lazy domain))
      in
      Option.map
        (fun term -> keep sort (id, term))
        (Quotation.reflect_fields e ctx r.kit r.token ~withhold ~domain:true
           written type_)
  | _ -> None

(* The application that a withheld goal stands for. *)
let application (r : Tc_run.t) ctx source ids =
  let e = r.e in
  match Values.view r source with
  | Term.VDef (id, [ Term.EApp key ])
    when id = Term.erased && Tc_run.at_origin r ctx -> (
      match Eval.force_operand e.core key with
      | Term.VLit (Term.Metavariable key) -> (
          match Hashtbl.find_opt r.stand_ins key with
          | Some (_, _, _, Tc_run.Restricted_application (id, term))
            when List.mem id ids ->
              Some (Session.eval e ctx term)
          | _ -> None)
      | _ -> None)
  | _ -> None

(* A product and an excluded function are in weak head form.
   Only use checked syntax here, never read back a reduced stand-in. *)
let checked_syntax (r : Tc_run.t) ctx checked type_ ids =
  let checked = Unify.instantiate_solved r.e.core ctx.Context.level checked in
  let e = r.e in
  let reflect term =
    Option.map (Session.eval e ctx)
      (Quotation.reflect_tc_term ~operand:true e ctx r.kit term (lazy type_))
  in
  match Term.spine_view [] checked with
  | Term.Pi _, [] -> reflect checked
  | Term.Def id, _
    when (Session.builtin e "PATH" = Some id
         || Session.builtin e "PATHP" = Some id)
         && Restricted_clauses.arithmetic e ids ->
      path_type r ctx checked (lazy type_)
  | Term.Def id, _ when List.mem id ids -> reflect checked
  | Term.Def id, arguments when ids <> [] ->
      Option.bind (Restricted_clauses.head e ctx.level ids id arguments) reflect
  | _ -> None
