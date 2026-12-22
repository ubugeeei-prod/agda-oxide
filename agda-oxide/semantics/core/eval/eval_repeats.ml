module Operands = Eval_operands

(* The outcome of matching a rewrite rule: it applies, it cannot apply, it
   may apply once the blocker is resolved, or agx cannot decide whether two
   occurrences of a variable are convertible, which leaves the application
   stuck without trying the remaining rules. *)
type outcome = Matched | Unmatched | Waiting of int | Undecided

(* Agda compares a repeated pattern variable with its first binding by
   typed conversion. Without types, agx decides the cases that do not
   depend on them: identical values are convertible, and distinct
   constructors or literals are not. At a datatype without eta
   ([first_order]), distinct variables, constructors, and postulates
   without rules are not convertible either, nor are their applications
   to arguments that are not. A lambda or a stuck function could be
   convertible with something else, so those stay undecided. A mismatch
   is reported only when it is certain. *)
let rec same_value (engine : Operands.engine) st first_order left right =
  if left == right then Matched
  else (
    Term.tick st;
    Term.enter st;
    let datatype_constructor constructor =
      not
        (Term.eta_record st (Term.constructor_info st constructor).Term.datatype)
    in
    let type_constructor id =
      id >= 0
      &&
      match st.Term.globals.(id).Term.definition with
      | Term.Datatype info -> info.defined
      | _ -> false
    in
    (* A head that no rule or clause can change. *)
    let settled = function
      | Term.VRigid (variable, _) -> Some (-variable - 1)
      | Term.VDef (id, _)
        when st.Term.globals.(id).Term.definition = Term.Axiom
             && Term.rewrite_rules_for st id = [] ->
          Some id
      | Term.VCon (constructor, _) when datatype_constructor constructor ->
          Some constructor
      | _ -> None
    in
    (* Two applications of one head differ when their arguments do, if the
       head cannot compute and their type has no eta. *)
    let rec spines certain left right =
      match (left, right) with
      | [], [] -> Matched
      | Term.EApp left :: lefts, Term.EApp right :: rights -> (
          let left = Operands.force_operand st left in
          let right = Operands.force_operand st right in
          match same_value engine st false left right with
          | Matched -> spines certain lefts rights
          | Unmatched when not certain -> Undecided
          | outcome -> outcome)
      | Term.EProj (field, left) :: lefts, Term.EProj (other, right) :: rights
        when field = other && left = right ->
          spines certain lefts rights
      | _ -> if certain then Unmatched else Undecided
    in
    let rec fields first_order left right =
      match (left, right) with
      | left :: lefts, right :: rights -> (
          let left = Operands.force_operand st left in
          let right = Operands.force_operand st right in
          match same_value engine st first_order left right with
          | Matched -> fields first_order lefts rights
          | outcome -> outcome)
      | _ -> Matched
    in
    let outcome =
      match (engine.force st left, engine.force st right) with
      | Term.VFlex (meta, _), _ | _, Term.VFlex (meta, _) -> Waiting meta
      | Term.VBlocked (_, _, blocker), _
        when blocker <> Term.rigid && not (Term.is_undefined blocker) ->
          Waiting blocker
      | _, Term.VBlocked (_, _, blocker)
        when blocker <> Term.rigid && not (Term.is_undefined blocker) ->
          Waiting blocker
      (* Distinct type constructors cannot coincide. This also applies to
         the types of eta records, independently of their inhabitants. *)
      | Term.VDef (a, _), Term.VDef (b, _)
        when a <> b && type_constructor a && type_constructor b ->
          Unmatched
      | Term.VLevel (a, []), Term.VLevel (b, []) when a = b -> Matched
      | Term.VLam (a, l), Term.VLam (b, r)
        when a.visibility = b.visibility
             && a.erased = b.erased
             && a.irrelevant = b.irrelevant -> (
          (* Ordinary levels grow from zero. Each nested comparison
             enters a deeper frame and gets its own temporary level.
             Only a successful comparison establishes a match. *)
          let fresh = Term.VRigid (max_int - st.depth, []) in
          let x = engine.instantiate st l fresh in
          let y = engine.instantiate st r fresh in
          match same_value engine st false x y with
          | Unmatched -> Undecided
          | outcome -> outcome)
      | Term.VLit left, Term.VLit right ->
          if Term.equal_literals left right then Matched else Unmatched
      | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number),
          Term.VCon (constructor, [ predecessor ]) )
      | ( Term.VCon (constructor, [ predecessor ]),
          Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) )
        when constructor = st.nat_suc ->
          let predecessor = Operands.force_operand st predecessor in
          if Term.natural_zero number then Unmatched
          else
            same_value engine st true
              (Term.VLit (Term.natural_pred number))
              predecessor
      (* Distinct constructors at one type belong to a datatype, since a
         record has one. *)
      | Term.VCon (left, lefts), Term.VCon (right, rights) ->
          if left <> right then Unmatched
          else fields (left = st.nat_suc) lefts rights
      (* A record with eta: compare the fields with the other side's
         projections, as conversion does. *)
      | Term.VCon (constructor, values), other
      | other, Term.VCon (constructor, values)
        when not (datatype_constructor constructor) ->
          let info =
            Term.datatype_info st
              (Term.constructor_info st constructor).Term.datatype
          in
          (* Irrelevant fields are convertible. *)
          let rec go field = function
            | [] -> Matched
            | _ :: values when Term.irrelevant_field info field ->
                go (field + 1) values
            | value :: values -> (
                let value = Operands.force_operand st value in
                match
                  same_value engine st false value
                    (engine.project st other field
                       info.Term.projections.(field))
                with
                | Matched -> go (field + 1) values
                | outcome -> outcome)
          in
          go 0 (List.rev values)
      | (Term.VRigid (left, lefts) as head), Term.VRigid (right, rights)
        when left = right ->
          spines (first_order && settled head <> None) lefts rights
      | ( ((Term.VDef (left, lefts) | Term.VBlocked (left, lefts, _)) as head),
          (Term.VDef (right, rights) | Term.VBlocked (right, rights, _)) )
        when left = right ->
          spines (first_order && settled head <> None) lefts rights
      | Term.VLit _, other | other, Term.VLit _ -> (
          match settled other with
          | Some _ when first_order -> Unmatched
          | _ -> Undecided)
      | left, right -> (
          match (settled left, settled right) with
          | Some left, Some right when first_order && left <> right -> Unmatched
          | _ -> Undecided)
    in
    st.depth <- st.depth - 1;
    outcome)

let rec match_literal (engine : Operands.engine) st literal value =
  Term.tick st;
  match (literal, engine.force st value) with
  | _, Term.VLit other ->
      if Term.equal_literals literal other then Matched else Unmatched
  | ( ((Term.Nat _ | Term.Wide_nat _) as number),
      Term.VCon (constructor, [ predecessor ]) )
    when constructor = st.Term.nat_suc && st.nat_suc >= 0 ->
      let predecessor = Operands.force_operand st predecessor in
      if Term.natural_zero number then Unmatched
      else match_literal engine st (Term.natural_pred number) predecessor
  | _, Term.VFlex (meta, _) -> Waiting meta
  | _, Term.VBlocked (_, _, blocker) when blocker <> Term.rigid ->
      Waiting blocker
  | _ -> Unmatched
