(* Agda's non-linear patterns apply a variable to distinct locals, as in
   [λ x → suc (f x)]. A match solves it by abstracting the value over those
   locals. *)
module Operands = Eval_operands

exception Escapes

let explicit = Term.explicit "x"

(* What reading back one value shares: the [locals] and [arguments] of the
   match, listed outermost first, and the other levels met so far. Those
   belong to the context of the match. The closure captures each of them
   once, after the arguments, in the slot stored beside it. *)
type frame = {
  engine : Operands.engine;
  locals : int list;
  arguments : int list;
  arity : int;
  mutable captured : (int * int * Term.operand) list;
  mutable count : int;
}

let capture frame under level =
  let slot =
    match List.find_opt (fun (other, _, _) -> other = level) frame.captured with
    | Some (_, slot, _) -> slot
    | None ->
        let slot = frame.count in
        let operand = { Term.operand_raw = Term.VRigid (level, []) } in
        frame.captured <- (level, slot, operand) :: frame.captured;
        frame.count <- slot + 1;
        slot
  in
  Term.Var (under + frame.arity + slot)

let rec position level index = function
  | [] -> -1
  | other :: _ when other = level -> index
  | _ :: rest -> position level (index + 1) rest

(* [inner] holds the locals of the [under] lambdas read so far, innermost
   first. *)
let variable frame inner under level =
  match position level 0 inner with
  | index when index >= 0 -> Term.Var index
  | _ -> (
      match position level 0 frame.arguments with
      | index when index >= 0 -> Term.Var (under + frame.arity - 1 - index)
      | _ ->
          if List.mem level frame.locals then raise Escapes;
          capture frame under level)

let rec read frame st inner under value =
  Term.tick st;
  Term.enter st;
  let term = read_node frame st inner under (frame.engine.force st value) in
  st.Term.depth <- st.Term.depth - 1;
  term

and read_node frame st inner under value =
  let below = read frame st inner under in
  let body closure =
    let fresh = max_int - st.Term.depth in
    read frame st (fresh :: inner) (under + 1)
      (frame.engine.instantiate st closure (Term.VRigid (fresh, [])))
  in
  let rec apply head = function
    | [] -> head
    | Term.EApp argument :: rest ->
        let head = apply head rest in
        Term.App (head, below (Operands.force_operand st argument))
    | Term.EProj (field, projection) :: rest ->
        Term.Proj (apply head rest, field, projection)
  in
  match value with
  | Term.VRigid (level, spine) -> apply (variable frame inner under level) spine
  | Term.VFlex (meta, spine) -> apply (Term.Meta meta) spine
  | Term.VDef (id, spine) | Term.VBlocked (id, spine, _) ->
      apply (Term.Def id) spine
  | Term.VCon (constructor, fields) ->
      let rec applied = function
        | [] -> Term.Con constructor
        | field :: rest ->
            let head = applied rest in
            Term.App (head, below (Operands.force_operand st field))
      in
      applied fields
  | Term.VLit literal -> Term.Lit literal
  | Term.VLam (binder, closure) -> Term.Lam (binder, body closure)
  | Term.VLevel (constant, atoms) ->
      Operands.level_term constant
        (List.map (fun (atom, offset) -> (below atom, offset)) atoms)
  | Term.VPi (binder, domain, closure) ->
      let tactic term = below (frame.engine.eval st closure.Term.env term) in
      Term.Pi (Term.map_binder_terms tactic binder, below domain, body closure)
  | Term.VSort (Term.VUniverse level) -> Term.Sort (Term.Universe (below level))
  | Term.VSort (Term.VProposition level) ->
      Term.Sort (Term.Proposition (below level))
  | Term.VSort (Term.VStrict level) -> Term.Sort (Term.Strict (below level))
  | Term.VSort (Term.VOmega level) -> Term.Sort (Term.Omega level)
  | _ -> raise Escapes

(* Whether [value] is a variable outside [locals] applied to [argument] alone,
   which is its own abstraction. *)
let eta_variable st locals argument = function
  | Term.VRigid (level, [ Term.EApp operand ]) -> (
      (not (List.mem level locals))
      &&
      match Operands.force_operand st operand with
      | Term.VRigid (local, []) -> local = argument
      | _ -> false)
  | _ -> false

let rec lambdas count body =
  if count = 0 then body else lambdas (count - 1) (Term.Lam (explicit, body))

(* [over engine st ~locals ~arguments value] is a function that returns
   [value] at [arguments], levels of [locals] listed outermost first. It is
   [Null] when [value] uses another of the [locals], or a form that cannot be
   read back without the level of the surrounding context. *)
let over (engine : Operands.engine) st ~locals ~arguments value =
  match (arguments, engine.force st value) with
  | [ argument ], (Term.VRigid (level, _) as value)
    when eta_variable st locals argument value ->
      This (Term.VRigid (level, []))
  | _, value -> (
      let depth = st.Term.depth in
      let arity = List.length arguments in
      let frame =
        { engine; locals; arguments; arity; captured = []; count = 0 }
      in
      match read frame st [] 0 value with
      | exception Escapes ->
          Term.restore_depth st depth;
          Null
      | _ when arity = 0 -> This value
      | term ->
          let env =
            List.rev_map (fun (_, _, operand) -> operand) frame.captured
          in
          This
            (Term.VLam
               (explicit, { Term.env; Term.body = lambdas (arity - 1) term })))
