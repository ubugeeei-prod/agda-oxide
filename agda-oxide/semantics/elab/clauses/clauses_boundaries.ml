let apply_endpoint = Clauses_proof_elimination.apply_endpoint

(* Reduce a call of the function on a unary point constructor of a completed
   split. Only completed unary points can peel a constructor after
   [boundary_call]. Charge each step, then rebuild a single blocked
   call at a bare variable. Keep the original call if any branch
   is unavailable. Termination still sees the entire source term. *)
let reduce_point (e : Session.state) owner value =
  (* Whether the branch calls the function on its only field. *)
  let passes_field id = function
    | Some
        ( 1,
          Term.Bound
            (Term.Var 0, Term.Body (Term.App (Term.Def callee, Term.Var 0))) )
      ->
        callee = id
    | _ -> false
  in
  let rec descend id (split : Session.point_split) constructor field =
    Term.tick e.core;
    let info = Session.constructor_of e constructor in
    if
      info.Term.datatype <> split.data_id
      || info.fields <> 1
      || not (passes_field id split.points.(info.ordinal))
    then value
    else
      match field with
      | Term.VRigid (_, []) -> Eval.apply_global e.core id [ field ]
      | Term.VCon (next, [ argument ]) ->
          descend id split next (Eval.force_operand e.core argument)
      | _ -> value
  in
  match (e.point_split, Eval.observed e.core value) with
  | ( Some ({ Session.owner_id; arity = 1; _ } as split),
      Term.VBlocked
        ( id,
          [
            Term.EApp { Term.operand_raw = Term.VCon (constructor, [ field ]) };
          ],
          blocker ) )
    when id = owner_id && id = owner
         && blocker = Term.undefined id
         && e.core.operand_capture = None
         && (not (Eval.rewriting_active e.core))
         && not (Session.Ids.mem e.session.seals id) ->
      descend id split constructor (Eval.force_operand e.core field)
  | _ -> value

type endpoint = Zero | One

let check_endpoint (e : Session.state) (p : Session.problem) ctx token term
    boundary endpoint =
  let slot = boundary.Session.interval_slot in
  let name, text, expected =
    match endpoint with
    | Zero -> ("IZERO", "i0", boundary.at_zero)
    | One -> ("IONE", "i1", boundary.at_one)
  in
  let point =
    match Session.builtin e name with
    | Some id -> Term.VDef (id, [])
    | None -> raise (Term.Internal "a path type without its endpoints")
  in
  let at = Session.refine e ctx ~flexible:slot slot point in
  let actual = Eval.eval e.core at.Context.env term in
  (* The endpoint is a function of the arguments that later
     patterns bind. *)
  let expected = apply_endpoint e p at boundary expected in
  Term.set_origin e.core token;
  try
    let left = reduce_point e p.owner actual
    and right = reduce_point e p.owner expected in
    match
      Unify.undo_on_error e.core (fun () ->
          Unify.equate e.core at.level left right)
    with
    | () -> ()
    | exception Term.Mismatch ->
        (* A solved implicit carrier can still owe its universe.
           Check the solution in its original context before the
           typed comparison, which does not infer the level from a
           spine already specialized to an endpoint. *)
        if e.obligations <> [] then (
          Metas.settle e;
          Term.set_origin e.core token);
        (* At a boundary a partial argument may have empty extent.
           Compare checked endpoints at their refined type so each
           such argument is compared only on its own face. *)
        Point_endpoints.compare e p.owner at
          (Session.refresh e at p.target)
          left right
  with Term.Mismatch ->
    Session.fail e token
      (Printf.sprintf "%s != %s at the endpoint %s of the path"
         (Session.show e at actual)
         (Session.show e at expected)
         text)

(* The body of a clause that binds interval variables for a path is each
   endpoint of that path where the variable is the endpoint. *)
let check_boundaries e (p : Session.problem) ctx token term =
  List.iter
    (fun boundary ->
      check_endpoint e p ctx token term boundary Zero;
      check_endpoint e p ctx token term boundary One)
    p.boundaries
