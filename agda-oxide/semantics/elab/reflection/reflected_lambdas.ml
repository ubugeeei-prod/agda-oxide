module Values = Reflection_values
module Projections = Generated_projections

(* Resolve instance projections before a trial or an absurd split
   so termination checking retains the instance evidence. *)
let settle_tactic_instances (r : Tc_run.t) =
  let e = r.e in
  match e.instance_obligations with
  | _ :: _ as pending when Option.is_none e.core.solution_trail ->
      (* Older goals may still need arguments of the surrounding expression.
         Only detach the contiguous prefix created at this tactic site. *)
      let rec prefix acc = function
        | (goal : Session.instance_obligation) :: rest
          when goal.instance_token = r.token && goal.instance_path == e.path ->
            Term.tick e.core;
            prefix (goal :: acc) rest
        | _ when acc = [] -> ()
        | earlier ->
            e.instance_obligations <- List.rev acc;
            Fun.protect
              ~finally:(fun () ->
                e.instance_obligations <- e.instance_obligations @ earlier)
              (fun () -> ignore (Metas.settle_instances e))
      in
      prefix [] pending
  | _ -> ()

(* How a body is checked: [Reflected_terms.unreflect]. *)
type unreflect =
  ?infer:bool ->
  Tc_run.t ->
  Session.ctx ->
  Term.value ->
  Term.value ->
  Term.term

let refuse (r : Tc_run.t) =
  Session.unsupported r.e r.token "unquoting a pattern-matching lambda"

let refuse_in_trial (r : Tc_run.t) lambda =
  if !(r.catching) > 0 then
    Session.unsupported r.e r.token
      (lambda ^ " inside catchTC or runSpeculative")

(* Generated callbacks belong to the auxiliary that consumes them, even
   when checking one of them fails. *)
let scoped_callbacks (e : Session.state) define =
  let saved = e.generated in
  Fun.protect ~finally:(fun () -> e.generated <- saved) define

let auxiliary_name (e : Session.state) =
  e.auxiliaries <- e.auxiliaries + 1;
  Printf.sprintf "λ-%d" e.auxiliaries

(* [λ ()], from a single clause with a single absurd pattern. *)
let absurd_lambda (r : Tc_run.t) ctx ~absurd_pattern patterns expected =
  let e = r.e in
  let force = Eval.force_operand e.core in
  match List.map (Values.view r) (Values.items r (force patterns)) with
  | [ Term.VCon (arg, [ info; pattern ]) ] when arg = r.kit.arg -> (
      let info = force info in
      match Values.view r (force pattern) with
      | Term.VCon (id, [ _ ]) when id = absurd_pattern ->
          let absurd =
            { (Projections.placeholder r.token) with form = Parse.Absurd }
          in
          let pattern =
            match Values.argument_info r info with
            | Term.Explicit -> absurd
            | Term.Implicit -> { absurd with form = Parse.Braces absurd }
            | Term.Instance -> { absurd with form = Parse.Double_braces absurd }
          in
          settle_tactic_instances r;
          let clause : Parse.lam_clause =
            { patterns = [ pattern ]; body = None; local_where = None }
          in
          let form = Parse.Ext_lambda (None, [ clause ]) in
          Expression.check e ctx { absurd with form } expected
      | _ -> refuse r)
  | _ -> refuse r

(* Reconstruct ordinary clauses in the enclosing term's context.
   The compiler owns coverage, index refinement and dot checks.
   It must consume the generated callbacks before we leave scope. *)
let clause_lambda ~(unreflect : unreflect) (r : Tc_run.t) ctx clauses expected =
  let e = r.e in
  refuse_in_trial r "a pattern lambda";
  scoped_callbacks e @@ fun () ->
  let generation = Lazy.force r.generation in
  let node value =
    match
      Reflected_clauses.clause_node ~outer:ctx ~unreflect r generation value
    with
    | ([], []), node when node.Session.patterns <> [] -> node
    | _ -> refuse r
  in
  let nodes = List.map node clauses in
  let name = auxiliary_name e in
  let id =
    Session.add_function e ctx name
      (Eval.quote_signature e.core ctx.level expected)
  in
  (* The enclosing declaration owns the tactic's hole. It is still
     open until [unify] receives the compiled function. *)
  Definitions.define_function ~defer_metas:true e ctx id r.token nodes;
  (match (Term.global e.core id).Term.definition with
  | Term.Function { Term.tree = Some _; _ } -> ()
  | _ -> Session.unsupported e r.token "a postponed reflected pattern lambda");
  fst (Session.global_reference e ctx id ctx.level)

(* The projections of a clause without variables, and its body. *)
let projection_clause (r : Tc_run.t) ~clause ~projection value =
  let force = Eval.force_operand r.e.core in
  let field argument =
    match Projections.projection r projection argument with
    | Some id -> (id, [])
    | None -> refuse r
  in
  match value with
  | Term.VCon (id, [ telescope; patterns; body ])
    when let telescope = force telescope in
         id = clause && Values.items r telescope = [] ->
      let patterns = force patterns in
      let body = force body in
      let path = List.map field (Values.items r patterns) in
      if path = [] then refuse r;
      (path, body)
  | _ -> refuse r

(* Projection-only lambdas need the copattern planner. A field may
   depend on another or belong to a record without eta. *)
let copattern_lambda ~(unreflect : unreflect) (r : Tc_run.t) (ctx : Session.ctx)
    clauses expected =
  let e = r.e in
  let clause = Values.need e r.token "AGDACLAUSECLAUSE" in
  let projection = Values.need e r.token "AGDAPATPROJ" in
  let clauses = List.map (projection_clause r ~clause ~projection) clauses in
  refuse_in_trial r "a copattern lambda";
  (* There are no telescope entries. Keep the exact ambient context,
     including any enclosing clause's de Bruijn numbering. *)
  scoped_callbacks e @@ fun () ->
  let register key (path, body) =
    let check (inner : Session.ctx) domain =
      if inner.env != ctx.env then refuse r;
      unreflect r inner body domain
    in
    e.generated <-
      Session.Generated.add key (Session.Generated_term check) e.generated;
    ( ([], path),
      Some { (Projections.placeholder r.token) with form = Parse.Generated key }
    )
  in
  let name = auxiliary_name e in
  let id = Session.add_function e ctx name (Session.quote e ctx expected) in
  Projections.define_projected r ctx id name (List.mapi register clauses);
  fst (Session.global_reference e ctx id ctx.level)

(* Whether the first clause of a function starts with a pattern rather than
   with a projection. *)
let matches_argument (r : Tc_run.t) expected first =
  let e = r.e in
  match first with
  | Term.VCon (clause, [ _; patterns; _ ])
    when clause = Values.need e r.token "AGDACLAUSECLAUSE" -> (
      match Eval.force e.core expected with
      | Term.VPi _ -> (
          match Values.items r (Eval.force_operand e.core patterns) with
          | [] -> false
          | pattern :: _ ->
              let projection = Values.need e r.token "AGDAPATPROJ" in
              Option.is_none (Projections.projection r projection pattern))
      | _ -> false)
  | _ -> false

(* Unapplied reflected lambdas use the same clause checks as written ones. *)
let pattern_lambda ~(unreflect : unreflect) (r : Tc_run.t) ctx clauses spine
    expected =
  let absurd_clause = Values.need r.e r.token "AGDACLAUSEABSURD" in
  let absurd_pattern = Values.need r.e r.token "AGDAPATABSURD" in
  match (List.map (Values.view r) clauses, spine) with
  | [ Term.VCon (clause, [ _; patterns ]) ], [] when clause = absurd_clause ->
      absurd_lambda r ctx ~absurd_pattern patterns expected
  | first :: _, [] when matches_argument r expected first ->
      clause_lambda ~unreflect r ctx clauses expected
  | (_ :: _ as clauses), [] ->
      copattern_lambda ~unreflect r ctx clauses expected
  | _ -> refuse r
