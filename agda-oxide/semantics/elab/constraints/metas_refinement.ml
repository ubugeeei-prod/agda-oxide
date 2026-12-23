(* Refining a type that is not known yet: a hidden record that is projected
   and a function type for something that is applied. *)

let expand_eta = Metas_solutions.expand_eta

(* In a local map [λ f x → f x] both the target of the second lambda
   and the type of [f] can project hidden records. Expand only the typed
   record that owns this projection. The field metas keep their
   obligations, so the enclosing use must still determine the record. *)
let expand_projected_type (e : Session.state) meta field projection =
  let rec find remaining = function
    | [] -> false
    | _ when remaining = 0 -> false
    | obligation :: rest -> (
        Term.tick e.core;
        match obligation.Session.obligation_meta with
        | Term.VFlex (owner, _) when owner = meta -> (
            match Eval.force e.core obligation.obligation_type with
            | Term.VDef (data, _)
              when Session.Ids.find_opt e.session.fields projection
                   = Some (data, field) ->
                expand_eta e meta obligation;
                Term.meta_solved e.core meta
            | _ -> false)
        | _ -> find (remaining - 1) rest)
  in
  (not (Term.meta_frozen e.core meta)) && find 32 e.obligations

(* A path endpoint can mention the same projection of a hidden record
   below many binders. Waiting for the first failed comparison can
   enqueue an equation at every occurrence. Use matching projections
   only to request typed eta expansion. Ordinary conversion still has
   to determine every field and check both endpoints. *)
let prepare_path_endpoints (e : Session.state) ~first token inferred expected =
  let st = e.core in
  match (inferred, expected, e.obligations) with
  | ( Term.VDef (id, [ Term.EApp y; Term.EApp x; Term.EApp _; Term.EApp _ ]),
      Term.VDef (other, [ Term.EApp y'; Term.EApp x'; Term.EApp _; Term.EApp _ ]),
      obligation :: _ )
    when id >= 0 && id = st.faces.path && other = id
         && first < Term.meta_count st
         && obligation.obligation_token = token
         && st.call_inference = Term.Unique
         && st.solution_trail = None && st.operand_capture = None
         && not (Eval.rewriting_active st) ->
      (* Only inspect existing operands. Give each endpoint its own
         budget so a shared tree on one side cannot starve the other. *)
      let remaining = ref 0 and attempts = ref 0 in
      let rec visit depth a b =
        if !remaining > 0 && !attempts > 0 then (
          decr remaining;
          Term.tick st;
          if a != b then
            match (a, b) with
            | ( Term.VFlex (meta, Term.EProj (i, projection) :: _),
                Term.VRigid (_, [ Term.EProj (j, p) ]) )
              when i = j && projection = p && meta >= first
                   && Term.meta_origin st meta = token
                   && not (Term.meta_solved st meta) ->
                decr attempts;
                ignore (expand_projected_type e meta i projection)
            | Term.VDef (i, xs), Term.VDef (j, ys)
            | Term.VRigid (i, xs), Term.VRigid (j, ys)
              when depth > 0 && i = j ->
                spine (depth - 1) xs ys
            | Term.VCon (i, xs), Term.VCon (j, ys) when depth > 0 && i = j ->
                fields (depth - 1) xs ys
            | _ -> ())
      and spine depth xs ys =
        if !remaining > 0 && !attempts > 0 then
          match (xs, ys) with
          | Term.EApp a :: xs, Term.EApp b :: ys ->
              visit depth a.operand_raw b.operand_raw;
              spine depth xs ys
          | Term.EProj (i, p) :: xs, Term.EProj (j, q) :: ys when i = j && p = q
            ->
              decr remaining;
              Term.tick st;
              spine depth xs ys
          | _ -> ()
      and fields depth xs ys =
        if !remaining > 0 && !attempts > 0 then
          match (xs, ys) with
          | a :: xs, b :: ys ->
              visit depth a.Term.operand_raw b.Term.operand_raw;
              fields depth xs ys
          | _ -> ()
      in
      let prepare a b =
        remaining := 64;
        attempts := 4;
        visit 5 a.Term.operand_raw b.Term.operand_raw
      in
      prepare x x';
      prepare y y'
  | _ -> ()

(* A lambda can refine its type at once. For an application the
   guarded equation must wait for independent evidence. Fresh parts
   over a pattern spine have exactly the original scope. A nested
   helper may finish before the enclosing call fixes that type. Keep
   those parts with the owner for the enclosing settlement. *)
let refine_to_function ?(guard = false) (e : Session.state) ctx token binder
    type_ =
  let core = e.core in
  let head =
    match Eval.force core type_ with
    | Term.VFlex (meta, Term.EProj (field, projection) :: _)
      when e.defer_local_types && (not e.shadowing)
           && Options.cubical e.options = `None
           && binder.Term.visibility = Term.Explicit
           && expand_projected_type e meta field projection ->
        Eval.force core type_
    | other -> other
  in
  match head with
  | Term.VFlex (owner, spine)
    when List.for_all
           (function Term.EApp _ -> true | Term.EProj _ -> false)
           spine ->
      let arguments level =
        List.rev_map
          (function
            | Term.EApp value ->
                let value = Eval.force_operand e.core value in
                Eval.quote core level value
            | Term.EProj _ ->
                raise (Term.Internal "projection in a metavariable spine"))
          spine
      in
      let apply meta level =
        List.fold_left
          (fun fn argument -> Term.App (fn, argument))
          (Term.Meta meta) (arguments level)
      in
      (* Over a spine of distinct variables the new metavariables take the
         same spine. Over another spine they could never be solved from it,
         so they range over the context instead. *)
      let pattern =
        let rec distinct seen = function
          | [] -> true
          | Term.EApp value :: rest -> (
              let value = Eval.force_operand e.core value in
              match Eval.force core value with
              | Term.VRigid (level, []) when not (List.mem level seen) ->
                  distinct (level :: seen) rest
              | _ -> false)
          | Term.EProj _ :: _ -> false
        in
        distinct [] spine
      in
      let first = Term.meta_count core in
      let domain, codomain =
        if pattern then
          ( Eval.eval core ctx.Context.env
              (apply (Term.fresh_meta core) ctx.level),
            Term.App (apply (Term.fresh_meta core) (ctx.level + 1), Term.Var 0)
          )
        else
          let domain = Eval.eval core ctx.env (Session.fresh_meta e ctx) in
          (domain, Session.fresh_meta e (Session.bind e ctx "" binder domain))
      in
      if
        guard && e.nesting > 0
        && Option.is_none e.generalizing
        && (not (Term.meta_frozen core owner || core.metas.(owner).kept))
        && (pattern || Term.meta_birth core owner < owner)
      then Term.adopt_metas core ~first owner;
      let function_type =
        Term.VPi (binder, domain, { Term.env = ctx.env; Term.body = codomain })
      in
      if guard then (
        Term.set_origin core token;
        Unify.postpone_guarded core ctx.level type_ function_type)
      else Session.unify e ctx token type_ function_type;
      Some
        (match Eval.force core type_ with
        | Term.VPi _ as solved -> solved
        | _ -> function_type)
  | _ -> None
