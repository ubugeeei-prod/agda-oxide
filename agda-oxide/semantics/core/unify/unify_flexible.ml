module Metavariables = Unify_metavariables
module Spines = Unify_spines
module Variance = Unify_variance

(* One side of an equation between two distinct unsolved metavariables. *)
type side = #{ meta : int; spine : Term.spine; value : Term.value }

let[@inline] ordinary st side = not st.Term.metas.(side.#meta).Term.kept
let[@inline] frozen st side = st.Term.metas.(side.#meta).Term.frozen

(* A metavariable that is kept is tried last, and of two that are kept
   the older. A sealed local signature must solve its own holes before
   checking the body. Prefer an existing outer unknown as the
   representative, leaving its enclosing check responsible. *)
let prefers_right st left right =
  let mark = st.Term.signature_mark in
  ((not (ordinary st left)) && (ordinary st right || right.#meta > left.#meta))
  || (left.#meta < mark && right.#meta >= mark && ordinary st right)

let assign st level side other =
  Metavariables.assign st level side.#meta side.#spine
    (Eval.force st other.#value)

(* Either side may be the one whose scope contains the other. *)
let assign_either st level left right =
  if prefers_right st left right then
    assign st level right left || assign st level left right
  else assign st level left right || assign st level right left

(* [?F Γ (f Γ z) = ?A Γ]. A clause call permanently stuck on z
   cannot lose it. Prune the offending argument before later
   instantiations replace z with matchable constructors. *)
let prune_stuck_argument (engine : Spines.engine) st level side other =
  match side.#spine with
  | Term.EApp argument :: rest when ordinary st side && not (frozen st side)
    -> (
      let argument = Eval.force_operand st argument in
      match Eval.observed st (Eval.force st argument) with
      | Term.VBlocked
          ( fn,
            Term.EApp { Term.operand_raw = Term.VRigid (z, []) } :: arguments,
            blocker )
        when blocker = Term.rigid
             && Metavariables.clause_neutral st fn
             && (not (Eval.rewriting_active st))
             && z < Variance.max_polarity_arguments
             && Rename.full_context z (Eval.observed_spine st rest)
             && Variance.nonvariant_arguments st fn land (1 lsl z) = 0
             && engine.same_spine st level rest arguments
             && engine.same_spine st level rest other.#spine ->
          Metavariables.prune_neutral_arguments st level side.#meta side.#spine
            other.#value
      | _ -> ())
  | _ -> ()

let[@inline] writable st side =
  (not (frozen st side))
  && not (Metavariables.contains st side.#meta st.Term.preserved_meta_scopes)

(* Distinct heads applied to linear variable spines can only
   agree through their shared variables. Restrict ordinary
   holes on either side, leaving generalized families intact. *)
let narrow_to_shared st left right =
  if
    (ordinary st left || ordinary st right)
    && writable st left && writable st right
    && st.Term.operand_capture = None
    && not (Eval.rewriting_active st)
  then
    match
      ( Metavariables.argument_heads st [] 0 true left.#spine,
        Metavariables.argument_heads st [] 0 true right.#spine )
    with
    | Variables (left_arity, xs, true), Variables (right_arity, ys, true) ->
        if ordinary st left then
          Metavariables.narrow st left.#meta left_arity xs (stack_ fun x ->
              Metavariables.contains st x ys);
        if ordinary st right then
          Metavariables.narrow st right.#meta right_arity ys (stack_ fun y ->
              Metavariables.contains st y xs)
          [@nontail]
    | _ -> ()
