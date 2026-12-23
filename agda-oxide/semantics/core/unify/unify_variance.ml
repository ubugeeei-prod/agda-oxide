let blocks_pruning, eta_prefix =
  Unify_rigid_patterns.(blocks_pruning, eta_prefix)

include Unify_polarity

let nonvariant_slots = 64

(* A completed definition only depends on earlier groups. Keep the
   expensive outer analysis in the bounded field table with negative
   keys so its masks never stand in for a shared field calculation.
   Keep the pair-specific intersection outside the saved result. *)
let completed_mask st id =
  let scope = st.Term.scope in
  let compute () = compute_nonvariant ~calls:Inspect st id in
  match Term.global st id with
  | {
   Term.sealed = false;
   definition = Term.Function { tree = Some tree; builtin = None; _ };
   _;
  }
    when id >= 0
         && id < scope.completed_globals
         && st.call_inference = Term.Lossy
         && st.faces.path < 0 && st.operand_capture = None
         && (not scope.reading_line)
         && (not scope.reading_endpoint)
         && not (Eval.rewriting_active st) -> (
      let key = lnot id and slot = id lxor (id lsr 4) land 7 in
      match scope.field_groups.(slot) with
      | Some (owner, source, epoch, mask)
        when owner = key && source == tree && epoch = st.retractions ->
          Term.tick st;
          mask
      | _ ->
          let before = st.fuel in
          let mask = compute () in
          if before - st.fuel > 65536 then
            scope.field_groups.(slot) <- Some (key, tree, st.retractions, mask);
          mask)
  | _ -> compute ()

(* A shared parameter is unused only if neither field observes it.
   Keep later arguments local to the selected field. Inspect one sibling
   directly so the two helpers never ask each other for a joint mask. *)
let field_nonvariant st id =
  let mask = completed_mask st id in
  let field = Term.global st id in
  match (field.Term.call_plan, field.definition) with
  | ( Term.Pair_member member,
      Term.Function { Term.tree = Some tree; Term.builtin = None; _ } )
    when tree == member.source && not field.sealed -> (
      let owner = Term.global st member.owner in
      match (owner.Term.call_plan, owner.definition) with
      | ( Term.Pair_call pair,
          Term.Function { Term.tree = Some source; Term.builtin = None; _ } )
        when source == pair.source && (not owner.sealed)
             && (id = pair.first || id = pair.second)
             && not (Term.global st pair.record).Term.sealed -> (
          let other = if id = pair.first then pair.second else pair.first in
          let shared = (1 lsl min max_polarity_arguments pair.arity) - 1 in
          match Term.global st other with
          | {
           Term.sealed = false;
           Term.definition =
             Term.Function { Term.tree = Some body; Term.builtin = None; _ };
           _;
          }
            when body == member.sibling ->
              let ordinary =
                if mask land shared = 0 then mask
                else
                  mask
                  land (lnot shared
                       lor compute_nonvariant ~calls:Inspect st other)
              in
              if
                ordinary land shared = shared
                || Term.rewrite_rules_for st id <> []
                || Term.rewrite_rules_for st other <> []
                || Term.rewrite_rules_for st member.owner <> []
              then ordinary
              else
                ordinary
                lor shared_fields ~check_owner:false st member.owner pair.arity
                      [: id; other :]
          | _ -> mask)
      | _ -> mask)
  | _ -> mask

(* A conversion fixes visible definitions, their types and aliases.
   Reuse only at the entry solutions. Alias recursion has different
   semantics and never consults or populates these slots. *)
let nonvariant_arguments st id =
  let cache = st.Term.scope in
  match Term.global st id with
  | {
   Term.sealed = false;
   Term.definition =
     Term.Function { Term.tree = Some tree; Term.builtin = None; _ };
   _;
  }
    when Eval.can_reuse_opening st -> (
      let slot = id land (nonvariant_slots - 1) in
      match
        if Array.length cache.Term.nonvariant = 0 then None
        else cache.nonvariant.(slot)
      with
      | Some (head, source, mask) when head = id && source == tree ->
          Term.tick st;
          mask
      | _ ->
          let before = st.fuel in
          let mask = field_nonvariant st id in
          (* A hit costs one step. Skip cheaper or incomplete analyses. *)
          if before - st.fuel > 1 then (
            if Array.length cache.nonvariant = 0 then
              cache.nonvariant <- Array.make nonvariant_slots None;
            cache.nonvariant.(slot) <- Some (id, tree, mask));
          mask)
  | _ -> field_nonvariant st id

(* A sealed function waits for clauses it is not shown here, which no
   equation can supply: its applications are stuck for good. *)
let[@inline] settled st blocker =
  if
    Term.is_undefined blocker
    && (Term.global st (Term.undefined_function blocker)).Term.sealed
  then Term.rigid
  else blocker

(* A frozen metavariable stands for a generalized variable, which upstream
   substitutes before retrying the equations that wait on it. Two calls
   stuck on it are then stuck on the same variable, so their arguments can
   be compared. Only that comparison treats it as fixed: agx may still meet
   the metavariable itself, and nothing else may fail on it. The same
   spine test applies to a missing clause both before and during
   inversion, when the opposite call waits for a metavariable. *)
let[@inline] fixed_for_spine st blocker =
  Term.is_undefined blocker || blocker = Term.rigid
  || (blocker >= 0 && st.Term.metas.(blocker).Term.frozen)

(* A split on a datatype with no constructors cannot select a body,
   even if the scrutinee is solved later. Only follow a bounded prefix
   of binders. Other trees keep the ordinary blocked-call rules. *)
let empty_eliminator st id =
  let rec empty fuel = function
    | Term.Bind rest when fuel > 0 -> empty (fuel - 1) rest
    | Term.Split { data; branches; _ } when Iarray.length branches = 0 ->
        let info = Term.datatype_info st data in
        info.defined && Array.length info.constructors = 0
    | _ -> false
  in
  id >= 0
  && (not (Term.rewrite_uninvertible st id))
  &&
  match Term.global st id with
  | {
   Term.sealed = false;
   definition =
     Term.Function { tree = Some tree; builtin = None; constant = None };
   _;
  } ->
      empty 32 tree
  | _ -> false
