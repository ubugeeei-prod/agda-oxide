(* A checked binary builder can expose its level only through an
   application of the section. Look for the same builder and the same
   rigid slot on both sides. The operation need not be injective.
   Only conversion of the original records can justify the trial. *)
let call_witness core first same xs m slot op (q : Term.postponed) =
  match (q.left, q.right) with
  | ( Term.VCall
        ( id,
          _ :: _
          :: Term.EApp { operand_raw = Term.VFlex (alias, args) as inferred }
          :: Term.EApp peer
          :: _,
          Term.VCon (k, _) ),
      Term.VFlex (other, _) )
    when id = op && k >= 0
         && k < core.Term.scope.completed_globals
         && Term.eta_record core (Term.constructor_info core k).datatype
         && Term.meta_solved core alias
         && Term.meta_birth core alias >= first
         && Term.meta_solved core other
         && Term.meta_birth core other >= first
         && same xs args -> (
      match Eval.force core inferred with
      | Term.VFlex
          (n, Term.EApp { operand_raw = Term.VCall (f, _, Term.VCon _) } :: ys)
        when n = m && f = op && same xs ys -> (
          match
            (Eval.expose_solution core q.right, Eval.force core peer.operand_raw)
          with
          | ( Term.VCall
                ( g,
                  _ :: _
                  :: Term.EApp { operand_raw = Term.VRigid (i, []) }
                  :: Term.EApp { operand_raw = Term.VRigid (j, []) }
                  :: _,
                  Term.VCon (d, _) ),
              Term.VRigid (a, []) ) ->
              g = op && a = slot && i = slot && j = slot && k = d
          | _ -> false)
      | _ -> false)
  | _ -> false

(* A level inside a section can still be open after its outer level
   has been solved. Compare the generic join with its record instance
   only when a separate equation fixes the section at that endpoint. *)
let solve ~early core first (eq : Term.postponed) =
  let rec prefix limit level seen = function
    | [] -> seen
    | Term.EApp { operand_raw = Term.VRigid (i, []) } :: tail
      when i >= 0 && i < limit ->
        Term.tick core;
        prefix i level (seen || i = level) tail
    | _ -> false
  in
  let same xs ys =
    List.equal
      (fun x y ->
        Term.tick core;
        match (x, y) with
        | ( Term.EApp { operand_raw = Term.VRigid (i, []) },
            Term.EApp { operand_raw = Term.VRigid (j, []) } ) ->
            i = j
        | _ -> false)
      xs ys
  in
  let left =
    match eq.left with
    | Term.VLevel (0, [ ((Term.VRigid _, 0) as a); ((Term.VFlex _, 0) as b) ])
      when early && eq.arguments = 1 && not eq.guarded ->
        Term.VLevel (0, [ b; a ])
    | other -> other
  in
  match (left, eq.right) with
  | ( Term.VLevel
        ( 0,
          [
            ( (Term.VFlex
                 (m, Term.EApp { operand_raw = Term.VRigid (x, []) } :: xs) as
               hole),
              0 );
            ((Term.VRigid (a, []) as level), 0);
          ] ),
      bound )
    when core.Term.call_inference = Term.Lossy
         && core.faces.path < 0 && (not eq.guarded)
         && core.operand_capture = None
         && (not (Eval.rewriting_active core))
         && Term.meta_origin core m = eq.origin
         && eq.arguments = 1 && eq.level <= 32
         && x = eq.level - 1
         && (not
               (Term.meta_solved core m || Term.meta_frozen core m
              || core.metas.(m).kept))
         && Term.meta_birth core m >= first
         && prefix x a false xs -> (
      let commit (q : Term.postponed) =
        Unify.trial ~commit:true core (fun () ->
            Unify.resume core eq (fun () ->
                Unify.equate core eq.level hole level;
                if
                  not
                    (Term.meta_solved core m
                    && Unify.convertible core eq.level eq.left eq.right)
                then raise Term.Mismatch);
            if not (Unify.convertible core q.level q.left q.right) then
              raise Term.Mismatch)
        = Unify.Fits
      in
      let endpoint arg (q : Term.postponed) =
        match Eval.force core q.left with
        | Term.VFlex (id, Term.EApp c :: tail) when id = m && same xs tail -> (
            let value = Eval.force_operand core c in
            match Eval.force core value with
            | Term.VCon (k, _ :: _) ->
                Term.eta_record core (Term.constructor_info core k).datatype
                && Unify.convertible core q.level
                     (Eval.force_operand core arg)
                     value
                && commit q
            | _ -> false)
        | _ -> false
      in
      let direct (q : Term.postponed) =
        match (q.left, q.right) with
        | ( Term.VFlex
              (n, Term.EApp { operand_raw = Term.VCon (k, _ :: _) } :: ys),
            Term.VFlex (alias, _) )
          when n = m && same xs ys
               && Term.meta_solved core alias
               && Term.meta_birth core alias >= first
               && Term.eta_record core (Term.constructor_info core k).datatype
          ->
            Unify.resume core q (fun () ->
                match Eval.force core q.right with
                | Term.VRigid (j, []) when a = j -> commit q
                | _ -> false)
        | _ -> false
      in
      let via_alias arg (q : Term.postponed) =
        match (q.left, q.right) with
        | Term.VFlex (alias, args), Term.VRigid (j, [])
          when j = a
               && Term.meta_solved core alias
               && Term.meta_birth core alias >= first
               && same xs args ->
            Unify.resume core q (fun () -> endpoint arg q)
        | _ -> false
      in
      let rec search test budget = function
        | [] -> false
        | _ when budget = 0 -> false
        | (q : Term.postponed) :: rest ->
            Term.tick core;
            (not q.guarded) && q.arguments > 0 && q.origin <> eq.origin
            && q.level >= eq.level && test q
            || search test (budget - 1) rest
      in
      let rec calls op budget = function
        | [] -> false
        | _ when budget = 0 -> false
        | (q : Term.postponed) :: rest ->
            Term.tick core;
            if
              (not q.guarded) && q.arguments = 1 && q.level = x
              && q.origin <> eq.origin
              && call_witness core first same xs m a op q
            then
              Unify.resume core q (fun () ->
                  (not (Unify.convertible core q.level q.left q.right))
                  && commit q)
            else calls op (budget - 1) rest
      in
      match bound with
      | Term.VLevel
          ( 0,
            [
              (Term.VRigid (b, []), 0);
              ( Term.VFlex
                  ( n,
                    Term.EApp { operand_raw = Term.VCall (op, _, Term.VCon _) }
                    :: ys ),
                0 );
            ] )
        when early && core.retain_calls && a = b && n = m && same xs ys
             && op >= 0
             && op < core.scope.completed_globals ->
          calls op 64 core.postponed
      | Term.VRigid (b, []) when early && a = b ->
          search direct 128 core.postponed
      | Term.VLevel
          ( 0,
            [
              (Term.VFlex (n, Term.EApp arg :: ys), 0); (Term.VRigid (b, []), 0);
            ] )
        when (not early) && a = b && m = n && same xs ys ->
          search (via_alias arg) 128 core.postponed
      | _ -> false)
  | _ -> false

(* A bound alone is insufficient. Look for an independent equality at
   an eta record after ordinary retries stall, before checking more bodies.
   Keep both equations on the queue for ordinary checking. *)
let settle core =
  (* Retrying either comparison can discard the other section's
     endpoint. Check both candidates against the same bounded queue
     before resuming ordinary inference. Each trial rechecks its
     witness, including any assignments already made here. *)
  let rec scan budget calls endpoints = function
    | [] ->
        let try_first qs =
          List.exists
            (solve ~early:true core core.Term.scope.completed_metas)
            (List.rev qs)
        in
        let applied = try_first calls in
        try_first endpoints || applied
    | _ when budget = 0 ->
        List.exists
          (solve ~early:true core core.Term.scope.completed_metas)
          (List.rev endpoints)
    | (q : Term.postponed) :: rest -> (
        Term.tick core;
        if q.guarded || q.arguments <> 1 then
          scan (budget - 1) calls endpoints rest
        else
          match (q.left, q.right) with
          | ( Term.VLevel (0, [ (Term.VFlex _, 0); (Term.VRigid _, 0) ]),
              Term.VRigid (_, []) ) ->
              scan (budget - 1) calls (q :: endpoints) rest
          | ( Term.VLevel (0, [ (Term.VRigid _, 0); (Term.VFlex _, 0) ]),
              Term.VLevel
                ( 0,
                  [
                    (Term.VRigid (_, []), 0);
                    ( Term.VFlex
                        (_, Term.EApp { operand_raw = Term.VCall _ } :: _),
                      0 );
                  ] ) ) ->
              scan (budget - 1) (q :: calls) endpoints rest
          | _ -> scan (budget - 1) calls endpoints rest)
  in
  core.Term.postponed <> []
  && core.call_inference = Term.Lossy
  && core.solution_trail = None && core.faces.path < 0
  && core.operand_capture = None
  && (not (Eval.rewriting_active core))
  && scan 512 [] [] core.postponed
