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

(* Whether [spine] has variables below [limit] in decreasing order, with
   [level] among them. *)
let rec is_section core limit level seen = function
  | [] -> seen
  | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: tail
    when i >= 0 && i < limit ->
      Term.tick core;
      is_section core i level (seen || i = level) tail
  | _ -> false

let same_variables core xs ys =
  List.equal
    (fun x y ->
      Term.tick core;
      match (x, y) with
      | ( Term.EApp { Term.operand_raw = Term.VRigid (i, []) },
          Term.EApp { Term.operand_raw = Term.VRigid (j, []) } ) ->
          i = j
      | _ -> false)
    xs ys

(* The equation [?m Γ x ⊔ a = bound] below a section, where [x] is the
   latest variable and [a] a variable of [Γ]. *)
type open_level = {
  core : Term.t;
  first : int;  (** The metavariables from here on are of this declaration. *)
  equation : Term.postponed;
  meta : int;
  spine : Term.elim list;  (** [Γ], the latest variable first. *)
  hole : Term.value;  (** [?m Γ x] *)
  slot : int;  (** The level of [a]. *)
}

(* Solve [?m Γ x] as [a], if the equation and the witness then hold. *)
let commit { core; equation; meta; hole; slot; _ } (witness : Term.postponed) =
  Unify.trial ~commit:true core (fun () ->
      Unify.resume core equation (fun () ->
          Unify.equate core equation.level hole (Term.VRigid (slot, []));
          if
            not
              (Term.meta_solved core meta
              && Unify.convertible core equation.level equation.left
                   equation.right)
          then raise Term.Mismatch);
      if not (Unify.convertible core witness.level witness.left witness.right)
      then raise Term.Mismatch)
  = Unify.Fits

let is_solved_alias { core; first; _ } alias =
  Term.meta_solved core alias && Term.meta_birth core alias >= first

let is_eta_constructor core id =
  Term.eta_record core (Term.constructor_info core id).datatype

(* The witness [?m Γ (c …) = a] itself. *)
let commit_direct ({ core; meta; spine; slot; _ } as open_level)
    (q : Term.postponed) =
  match (q.left, q.right) with
  | ( Term.VFlex
        (n, Term.EApp { operand_raw = Term.VCon (constructor, _ :: _) } :: ys),
      Term.VFlex (alias, _) )
    when n = meta
         && same_variables core spine ys
         && is_solved_alias open_level alias
         && is_eta_constructor core constructor ->
      Unify.resume core q (fun () ->
          match Eval.force core q.right with
          | Term.VRigid (j, []) when slot = j -> commit open_level q
          | _ -> false)
  | _ -> false

(* A witness [?n Γ = a] where [?n] stands for [?m Γ argument]. *)
let commit_alias ({ core; meta; spine; slot; _ } as open_level) argument
    (q : Term.postponed) =
  match (q.left, q.right) with
  | Term.VFlex (alias, args), Term.VRigid (j, [])
    when j = slot
         && is_solved_alias open_level alias
         && same_variables core spine args ->
      Unify.resume core q (fun () ->
          match Eval.force core q.left with
          | Term.VFlex (id, Term.EApp endpoint :: tail)
            when id = meta && same_variables core spine tail -> (
              let value = Eval.force_operand core endpoint in
              match Eval.force core value with
              | Term.VCon (constructor, _ :: _) ->
                  is_eta_constructor core constructor
                  && Unify.convertible core q.level
                       (Eval.force_operand core argument)
                       value
                  && commit open_level q
              | _ -> false)
          | _ -> false)
  | _ -> false

let rec search ({ core; equation; _ } as open_level) test budget = function
  | [] -> false
  | _ when budget = 0 -> false
  | (q : Term.postponed) :: rest ->
      Term.tick core;
      (not q.guarded) && q.arguments > 0
      && q.origin <> equation.origin
      && q.level >= equation.level && test q
      || search open_level test (budget - 1) rest

(* Look for a call of the builder [op] that relates the section's endpoint. *)
let rec search_calls
    ({ core; first; equation; meta; spine; slot; _ } as section) op budget =
  function
  | [] -> false
  | _ when budget = 0 -> false
  | (q : Term.postponed) :: rest ->
      Term.tick core;
      if
        (not q.guarded) && q.arguments = 1
        && q.level = equation.level - 1
        && q.origin <> equation.origin
        && call_witness core first (same_variables core) spine meta slot op q
      then
        Unify.resume core q (fun () ->
            (not (Unify.convertible core q.level q.left q.right))
            && commit section q)
      else search_calls section op (budget - 1) rest

(* Whether [?m] can be solved from equations of its own section. *)
let is_open_section core first (eq : Term.postponed) meta latest slot spine =
  core.Term.call_inference = Term.Lossy
  && core.faces.path < 0 && (not eq.guarded)
  && core.operand_capture = None
  && (not (Eval.rewriting_active core))
  && Term.meta_origin core meta = eq.origin
  && eq.arguments = 1 && eq.level <= 32
  && latest = eq.level - 1
  && (not
        (Term.meta_solved core meta || Term.meta_frozen core meta
       || core.metas.(meta).kept))
  && Term.meta_birth core meta >= first
  && is_section core latest slot false spine

(* A level inside a section can still be open after its outer level
   has been solved. Compare the generic join with its record instance
   only when a separate equation fixes the section at that endpoint. *)
let solve ~early core first (eq : Term.postponed) =
  let left =
    match eq.left with
    | Term.VLevel (0, [ ((Term.VRigid _, 0) as a); ((Term.VFlex _, 0) as b) ])
      when early && eq.arguments = 1 && not eq.guarded ->
        Term.VLevel (0, [ b; a ])
    | other -> other
  in
  match left with
  | Term.VLevel
      ( 0,
        [
          ( (Term.VFlex
               ( meta,
                 Term.EApp { operand_raw = Term.VRigid (latest, []) } :: spine
               ) as hole),
            0 );
          (Term.VRigid (slot, []), 0);
        ] )
    when is_open_section core first eq meta latest slot spine -> (
      let section = { core; first; equation = eq; meta; spine; hole; slot } in
      match eq.right with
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
        when early && core.retain_calls && slot = b && n = meta
             && same_variables core spine ys
             && op >= 0
             && op < core.scope.completed_globals ->
          search_calls section op 64 core.postponed
      | Term.VRigid (b, []) when early && slot = b ->
          search section (commit_direct section) 128 core.postponed
      | Term.VLevel
          ( 0,
            [
              (Term.VFlex (n, Term.EApp argument :: ys), 0);
              (Term.VRigid (b, []), 0);
            ] )
        when (not early) && slot = b && meta = n && same_variables core spine ys
        ->
          search section (commit_alias section argument) 128 core.postponed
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
