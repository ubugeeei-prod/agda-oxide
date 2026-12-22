(* Agda's non-linear patterns apply a variable to distinct locals, as in
   [λ x → suc (f x)]. A match solves it by abstracting the value over those
   locals. *)
module Operands = Eval_operands

exception Escapes

let explicit = Term.explicit "x"

(* [over engine st ~locals ~arguments value] is a function that returns
   [value] at [arguments], levels of [locals] listed outermost first. It is
   [Null] when [value] uses another of the [locals], or a form that cannot be
   read back without the level of the surrounding context. *)
let over (engine : Operands.engine) st ~locals ~arguments value =
  let arity = List.length arguments in
  (* Other levels belong to the context of the match. The closure captures
     each of them once, after the arguments. *)
  let captured = ref [] and count = ref 0 in
  let capture under level value =
    let slot =
      match List.find_opt (fun (other, _, _) -> other = level) !captured with
      | Some (_, slot, _) -> slot
      | None ->
          let slot = !count in
          captured := (level, slot, { Term.operand_raw = value }) :: !captured;
          incr count;
          slot
    in
    Term.Var (under + arity + slot)
  in
  let rec position level index = function
    | [] -> -1
    | other :: _ when other = level -> index
    | _ :: rest -> position level (index + 1) rest
  in
  (* [inner] holds the locals of the lambdas read so far, innermost first. *)
  let variable inner under level =
    match position level 0 inner with
    | index when index >= 0 -> Term.Var index
    | _ -> (
        match position level 0 arguments with
        | index when index >= 0 -> Term.Var (under + arity - 1 - index)
        | _ ->
            if List.mem level locals then raise Escapes;
            capture under level (Term.VRigid (level, [])))
  in
  let rec read inner under value =
    Term.tick st;
    Term.enter st;
    let below = read inner under in
    let fresh = max_int - st.Term.depth in
    let body closure =
      read (fresh :: inner) (under + 1)
        (engine.instantiate st closure (Term.VRigid (fresh, [])))
    in
    let rec apply head = function
      | [] -> head
      | Term.EApp argument :: rest ->
          let head = apply head rest in
          Term.App (head, below (Operands.force_operand st argument))
      | Term.EProj (field, projection) :: rest ->
          Term.Proj (apply head rest, field, projection)
    in
    let term =
      match engine.force st value with
      | Term.VRigid (level, spine) -> apply (variable inner under level) spine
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
          let tactic term = below (engine.eval st closure.Term.env term) in
          Term.Pi
            (Term.map_binder_terms tactic binder, below domain, body closure)
      | Term.VSort (Term.VUniverse level) ->
          Term.Sort (Term.Universe (below level))
      | Term.VSort (Term.VProposition level) ->
          Term.Sort (Term.Proposition (below level))
      | Term.VSort (Term.VStrict level) -> Term.Sort (Term.Strict (below level))
      | Term.VSort (Term.VOmega level) -> Term.Sort (Term.Omega level)
      | _ -> raise Escapes
    in
    st.depth <- st.depth - 1;
    term
  in
  match (arguments, engine.force st value) with
  | [ argument ], Term.VRigid (level, [ Term.EApp operand ])
    when (not (List.mem level locals))
         &&
         match Operands.force_operand st operand with
         | Term.VRigid (local, []) -> local = argument
         | _ -> false ->
      This (Term.VRigid (level, []))
  | _, value -> (
      let depth = st.Term.depth in
      match read [] 0 value with
      | exception Escapes ->
          Term.restore_depth st depth;
          Null
      | _ when arity = 0 -> This value
      | term ->
          let rec lambdas count body =
            if count = 0 then body
            else lambdas (count - 1) (Term.Lam (explicit, body))
          in
          let env = List.rev_map (fun (_, _, operand) -> operand) !captured in
          This
            (Term.VLam
               (explicit, { Term.env; Term.body = lambdas (arity - 1) term })))
