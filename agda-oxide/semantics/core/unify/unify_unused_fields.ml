module Metavariables = Unify_metavariables

(* After eta-expanding a record variable, a use of a sibling field does
   not mention this field. A bare occurrence still uses the whole record. *)
let rec uses_field child index field = function
  | Term.Var other -> index = other
  | Term.Proj (Term.Proj (Term.Var source, parent, _), other, _)
    when source = index && parent = field -> (
      match child with None -> true | Some nested -> nested = other)
  | Term.Proj (Term.Var source, other, _) when source = index -> field = other
  | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _ -> false
  | Term.Lam (_, body) -> uses_field child (index + 1) field body
  | Term.Pi (binder, domain, body) ->
      Term.binder_uses (uses_field child index field) binder
      || uses_field child index field domain
      || uses_field child (index + 1) field body
  | Term.App (fn, argument) ->
      uses_field child index field fn || uses_field child index field argument
  | Term.Proj (record, _, _) -> uses_field child index field record
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      uses_field child index field level
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      false

(* Whether [id] projects the field [field] of a record with eta whose fields
   are all relevant. [projection] finds the record of a projection. *)
let relevant st projection field id =
  match projection id with
  | Some (data, index) when index = field && Term.eta_record st data ->
      let info = Term.datatype_info st data in
      info.Term.defined
      && field < Array.length info.projections
      && info.projections.(field) = id
      && not (Array.exists Fun.id info.irrelevant)
  | _ -> false

(* Drop the newest [count] arguments, the field [field] of the field [child]
   of [source] and, for two of them, of [other], when [value] uses neither.
   [rest] are the arguments before them. *)
let drop_nested st level meta source other count child field rest value =
  match Metavariables.argument_heads st [] 0 true rest with
  | Metavariables.Variables (arity, variables, true)
    when Metavariables.contains st source variables
         && Metavariables.contains st other variables ->
      let body = Eval.quote st level value in
      let absent slot =
        not (uses_field (Some child) (level - 1 - slot) field body)
      in
      if absent source && (count = 1 || absent other) then (
        let solved = st.solved in
        let rec keep n = exclave_
          if n > 0 then true :: keep (n - 1)
          else if count = 1 then [ false ]
          else [ false; false ]
        in
        Metavariables.narrow st meta (arity + count) (keep arity) (fun x -> x);
        st.solved <> solved)
      else false
  | _ -> false

(* A binary motive may receive [p.snd.snd] and [q.snd.snd] while the
   result uses [p.fst], [q.fst] or [q.snd.fst]. Ordinary pruning can
   already have removed one unused record and its projection. Check
   both eta expansions, keeping the whole records in the pattern. *)
let prune_nested st projection level meta argument rest value =
  match Eval.force st argument with
  | Term.VRigid (source, [ Term.EProj (child, nested); Term.EProj (field, id) ])
    when relevant st projection field id && relevant st projection child nested
    -> (
      match rest with
      | Term.EApp arg :: tail -> (
          let arg = Eval.force_operand st arg in
          match Eval.force st arg with
          | Term.VRigid (other, [ Term.EProj (j, nested'); Term.EProj (i, id') ])
            when source <> other && field = i && child = j && nested = nested'
                 && id = id' ->
              drop_nested st level meta source other 2 child field tail value
          | _ ->
              drop_nested st level meta source source 1 child field rest value)
      | _ -> false)
  | _ -> false

(* Check which projected variable disappears after eta expansion. *)
let prune_field st projection level meta spine source value =
  (* In [?m p F (snd p) = F (fst p)] the record belongs to the
     final argument, not to the rigid head of the result. *)
  let #(source, bare) =
    match (spine, value) with
    | Term.EApp argument :: _, Term.VRigid (_, [ Term.EApp _ ]) -> (
        let argument = Eval.force_operand st argument in
        match Eval.force st argument with
        | Term.VRigid (record, [ Term.EProj _ ]) -> #(record, true)
        | _ -> #(source, false))
    | _, Term.VDef _ -> #(source, true)
    | _ -> #(source, false)
  in
  let rec absent = function
    | [ Term.EProj (field, id) ] ->
        relevant st projection field id
        && not
             (uses_field None
                (level - 1 - source)
                field
                (Eval.quote st level value))
    | [ Term.EProj (child, nested); Term.EProj (field, id) ]
      when relevant st projection field id
           && relevant st projection child nested ->
        (* In [?m g (g.snd.inv b) = g.snd.op a a], expanding the outer
           pair alone leaves [snd] on both sides. Expand its record too.
           A use of the whole [g.snd] still mentions [inv]. *)
        not
          (uses_field (Some child)
             (level - 1 - source)
             field
             (Eval.quote st level value))
    | _ :: rest ->
        Term.tick st;
        absent rest
    | [] -> false
  in
  let rec collect arity (keep @ local) whole projected spine @ local =
    match spine with
    | [] -> if whole && projected then exclave_ Some (arity, keep) else None
    | Term.EApp argument :: rest -> (
        let argument = Eval.force_operand st argument in
        Term.tick st;
        match Eval.force st argument with
        | Term.VRigid (variable, []) ->
            exclave_
            collect (arity + 1) (true :: keep)
              (whole || variable = source)
              projected rest
        | Term.VRigid (variable, ([ Term.EProj _ ] as field))
          when bare && arity = 0 && variable = source && absent field ->
            exclave_ collect (arity + 1) (false :: keep) whole true rest
        | Term.VRigid (variable, Term.EApp _ :: rest_of_field)
          when (not projected) && variable = source && absent rest_of_field ->
            exclave_ collect (arity + 1) (false :: keep) whole true rest
        | _ -> None)
    | Term.EProj _ :: _ -> None
  in
  match collect 0 [] false false spine with
  | None -> false
  | Some (arity, keep) ->
      let solved = st.solved in
      Metavariables.narrow st meta arity keep (fun keep -> keep);
      st.solved <> solved

(* The constructor of a record with eta whose fields are all relevant. *)
let invertible_record st constructor =
  let info = Term.constructor_info st constructor in
  Term.eta_record st info.Term.datatype
  && not
       (Array.exists Fun.id
          (Term.datatype_info st info.datatype).Term.irrelevant)

(* In [?m p (f .op (x .a) , g .op (x .b)) = p .a] neither
   component of the eta pair can supply a projection of [p].
   Invert the unique bare [p] if the remaining variables and all
   the observations in that pair are independent of it. Likewise,
   in [?m p q p.snd q.snd = p.fst] neither second field supplies
   the first. Require sibling fields of the same relevant eta record. *)
let project_input st projection meta spine source field id =
  let observation value =
    Term.tick st;
    match Eval.force st value with
    | Term.VRigid (r, [ Term.EApp arg; Term.EProj _ ]) when r <> source -> (
        let arg = Eval.force_operand st arg in
        match Eval.force st arg with
        | Term.VRigid (s, [ Term.EProj _ ]) -> s <> source
        | _ -> false)
    | _ -> false
  in
  let rec collect info slot at seen = function
    | [] ->
        seen && at >= 0
        && Metavariables.install st meta slot
             (Term.Proj (Term.Var at, field, id))
    | Term.EProj _ :: _ -> false
    | Term.EApp arg :: rest -> (
        let arg = Eval.force_operand st arg in
        Term.tick st;
        match Eval.force st arg with
        | Term.VRigid (r, []) when r <> source ->
            collect info (slot + 1) at seen rest
        | Term.VRigid (_, []) when at < 0 ->
            collect info (slot + 1) slot seen rest
        | Term.VRigid (_, [ Term.EProj (other, projection) ])
          when other <> field
               && other < Array.length info.Term.projections
               && info.projections.(other) = projection
               && not (Term.irrelevant_field info other) ->
            collect info (slot + 1) at true rest
        | Term.VCon (c, fs)
          when (not seen) && invertible_record st c && fs <> []
               && List.compare_length_with fs
                    (Term.constructor_info st c).Term.fields
                  = 0
               && List.for_all
                    (fun field ->
                      let field = Eval.force_operand st field in
                      observation field)
                    fs ->
            collect info (slot + 1) at true rest
        | _ -> false)
  in
  match projection id with
  | Some (data, index) when index = field && Term.eta_record st data ->
      let info = Term.datatype_info st data in
      info.Term.defined
      && field < Array.length info.projections
      && info.projections.(field) = id
      && (not (Term.irrelevant_field info field))
      && collect info 0 (-1) false spine
  | _ -> false
