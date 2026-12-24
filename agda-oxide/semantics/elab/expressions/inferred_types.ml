(* Nested proofs can have large calls in both indices of their inferred
   type. Recognize the shape of the completed relation, without assuming
   any equality between those indices or dropping either of them. *)
let indexed_relation e = function
  | Term.VDef (id, [ Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _ ])
    when id >= 0 && id < e.Session.core.scope.completed_globals -> (
      let data = Term.global e.core id in
      (not data.sealed)
      &&
      match data.definition with
      | Term.Datatype
          {
            record = false;
            defined = true;
            indices = 2;
            constructors = [| _ |];
            _;
          } ->
          true
      | _ -> false)
  | _ -> false

(* A projected proposition can reduce to a function type. Keep its
   binary relation only when the receiver selects a different completed
   function before the two operands arrive. A plain predicate may ignore
   a field of its input. Its type still needs ordinary readback. *)
let projected_relation core result = function
  | Term.VCall
      ( f,
        [
          Term.EApp
            {
              operand_raw =
                Term.VCall
                  ( g,
                    Term.EApp _ :: Term.EApp _ :: (Term.EApp _ :: _ as prefix),
                    Term.VCon (p, [ _; first ]) );
            };
          Term.EApp _;
        ],
        _ )
    when f >= 0
         && f < core.Term.scope.completed_globals
         && g >= 0
         && g < core.scope.completed_globals
         && p >= 0
         && Term.eta_record core (Term.constructor_info core p).datatype
         && (not ((Term.global core f).sealed || (Term.global core g).sealed))
         && Eval.force core first.operand_raw == result
         && List.compare_length_with prefix 32 <= 0
         && List.for_all (function Term.EApp _ -> true | _ -> false) prefix -> (
      let fn = Eval.apply_spine core (Eval.eval core [] (Term.Def g)) prefix in
      match Eval.force core fn with
      | Term.VDef (id, _) ->
          id <> g && id >= 0
          && id < core.scope.completed_globals
          && not (Term.global core id).sealed
      | _ -> false)
  | _ -> false

(* A nested clause may still be retractable when a local proof maps
   both endpoints through a record constructor. Keep its calls in the
   signature owned by the clause, so rollback discards them together. *)
let mapped_records core = function
  | Term.VDef
      ( _,
        [
          Term.EApp { operand_raw = Term.VCall (f, _, Term.VCon (c, _)) };
          Term.EApp { operand_raw = Term.VCall (g, _, Term.VCon (d, _)) };
          _;
          _;
        ] ) ->
      f = g && c = d && f >= 0
      && f < core.Term.scope.completed_globals
      && (not (Term.global core f).sealed)
      && c >= 0
      && Term.eta_record core (Term.constructor_info core c).datatype
  | _ -> false

(* Inverting a proof can leave both indices behind solved variables.
   Inspect one solution on each side. Preserve the two applications
   separately, even when they build the same record in different ways. *)
let solved_records core = function
  | Term.VDef
      ( id,
        Term.EApp { operand_raw = Term.VFlex (i, _) as x }
        :: Term.EApp { operand_raw = Term.VFlex (j, _) as y }
        :: rest )
    when core.Term.operand_capture = None
         && (not (Eval.rewriting_active core))
         && Term.meta_solved core i && Term.meta_solved core j -> (
      let ready f =
        f >= 0
        && f < core.scope.completed_globals
        && not (Term.global core f).sealed
      in
      match (Eval.expose_solution core x, Eval.expose_solution core y) with
      | ( (Term.VCall (f, _, Term.VCon (c, _)) as a),
          (Term.VCall (g, _, Term.VCon (d, _)) as b) )
        when ready f && ready g && c = d && c >= 0
             && Term.eta_record core (Term.constructor_info core c).datatype ->
          Some
            (Term.VDef
               ( id,
                 Term.EApp { operand_raw = a }
                 :: Term.EApp { operand_raw = b }
                 :: rest ))
      | _ -> None)
  | _ -> None

(* Keep checked calls in generated let signatures and inferred where
   types lifted over clause variables. Unfolding the proof fields here
   makes the enclosing clause compare their normal forms to the original
   call, even when the arguments are identical. *)
let local_type e (ctx : Session.ctx) type_ =
  let core = e.Session.core in
  if
    core.faces.path >= 0
    && core.call_inference = Term.Lossy
    && not (core.scope.reading_line || core.scope.reading_endpoint)
  then
    (* The arguments of a family can be inferred from its call but not
       always from its unfolding, which may read only some fields. *)
    Eval.quote_signature core ctx.level (Eval.expose_solution core type_)
  else if
    core.faces.path >= 0 || core.scope.reading_line
    || not (e.shadowing || (e.defer_local_types && e.where_prefix > 0))
  then Session.quote_type e ctx type_
  else if
    core.call_inference = Term.Lossy
    && (not e.shadowing) && e.nesting > 1 && e.unfolding.block < 0
    && not core.scope.reading_endpoint
  then
    if indexed_relation e type_ then
      if core.solution_trail = None || mapped_records core type_ then
        Eval.quote_let core ctx.level type_
      else
        match solved_records core type_ with
        | Some relation -> Eval.quote_let core ctx.level relation
        | None -> Session.quote_type e ctx type_
    else if core.solution_trail <> None then Session.quote_type e ctx type_
    else
      match type_ with
      (* Once the function type is exposed, preserve the predicates
         on its domain and result for the enclosing application. *)
      | Term.VPi _ -> Eval.quote_let core ctx.level type_
      | Term.VCall _ -> (
          (* Expose the record before retaining its parameter calls. Keeping
           the outer alias could infer fields that its body ignores. *)
          match Eval.force core type_ with
          | Term.VPi _ as result when projected_relation core result type_ ->
              Eval.quote_let core ctx.level type_
          | Term.VPi _ as result -> Eval.quote_let core ctx.level result
          | Term.VDef (id, _) as record
            when id >= 0
                 && id < core.scope.completed_globals
                 && Term.eta_record core id ->
              Eval.quote_let core ctx.level record
          | _ -> Session.quote_type e ctx type_)
      | _ -> Session.quote_type e ctx type_
  else if
    core.call_inference = Term.Unique
    || e.shadowing
       && core.call_inference = Term.Lossy
       &&
       match type_ with
       | Term.VCall
           (_, [ Term.EApp _; Term.EApp _ ], (Term.VDef _ | Term.VBlocked _)) ->
           true
       (* Quoting a local equality by its expanded endpoints can
             duplicate the complete proof of each argument. *)
       | Term.VCall (_, _, Term.VDef (id, _ :: _)) | Term.VDef (id, _ :: _) ->
           id >= 0
           && id < core.scope.completed_globals
           && core.solution_trail = None
           && (not core.scope.reading_endpoint)
           && Session.builtin e "EQUALITY" = Some id
       | _ -> false
  then Eval.quote_let core ctx.level type_
  else Session.quote_type e ctx type_

(* Build the codomain before closing an inferred local lambda. Once
   its indices have expanded, local_type cannot recover the calls. *)
let lambda_codomain e ctx type_ =
  if
    (e.Session.core.call_inference = Term.Lossy
    || e.nesting > 1 && e.unfolding.block < 0
       && (not
             (e.unfolding.abstract || e.unfolding.everything
            || e.core.scope.reading_endpoint))
       && Session.Ids.length e.session.macros = 0)
    && (not e.shadowing) && indexed_relation e type_
  then local_type e ctx type_
  else Session.quote_type e ctx type_
