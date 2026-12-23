module ClauseHeads = Unify_clause_heads
module Variance = Unify_variance

(* Upstream [headSymbol'] of a value: a stuck application counts by its
   function, a variable by itself. A value blocked on a metavariable has no
   head yet. *)
let value_head st value =
  match Eval.force st value with
  | Term.VCall _ | Term.VPending _ | Term.VField_transport _ -> assert false
  | Term.VBlocked (id, _, blocker) when Variance.settled st blocker = Term.rigid
    ->
      Some (ClauseHeads.Head_constant id)
  | Term.VDef (id, _) when id <> Term.erased ->
      Some (ClauseHeads.Head_constant id)
  | Term.VCon (constructor, _) -> Some (ClauseHeads.Head_constant constructor)
  | Term.VLit literal -> (
      match ClauseHeads.literal_head st literal with
      | ClauseHeads.Head_unknown -> None
      | head -> Some head)
  | Term.VRigid (variable, _) -> Some (ClauseHeads.Head_rigid variable)
  | Term.VPi _ -> Some ClauseHeads.Head_pi
  | Term.VSort _ -> Some ClauseHeads.Head_sort
  | Term.VDef _ | Term.VBlocked _ | Term.VFlex _ | Term.VLam _ | Term.VLevel _
    ->
      None

(* Upstream [isSuperRigid]: a head that no further argument can
   eliminate. *)
let super_rigid st = function
  | ClauseHeads.Head_pi | ClauseHeads.Head_sort | ClauseHeads.Head_rigid _
  | ClauseHeads.Head_unknown ->
      true
  | ClauseHeads.Head_argument _ -> false
  | ClauseHeads.Head_constant id -> (
      match (Term.global st id).Term.definition with
      | Term.Axiom | Term.Datatype _ -> true
      | Term.Constructor { Term.datatype; Term.fields; _ } ->
          fields = 0 || not (Term.datatype_info st datatype).Term.record
      | Term.Function _ | Term.Primitive _ -> false)

(* The head that [clause] returns when applied to [count] [arguments].
   Raise [Exit] when the clause needs more arguments, or when it returns
   an argument without a head. *)
let applied_head st count arguments (clause : ClauseHeads.clause) =
  if clause.arity > count then raise_notrace Exit;
  let head =
    match clause.result with
    | ClauseHeads.Head_argument position -> (
        match value_head st (List.nth arguments position) with
        | None -> raise_notrace Exit
        | Some head -> head)
    | head -> head
  in
  if count > clause.arity && not (super_rigid st head) then
    (ClauseHeads.Head_unknown, clause)
  else (head, clause)

(* An eta record result is compared by its fields, and upstream
   skips the comparison entirely when they are all irrelevant.
   Without the type at hand, leave such an equation open. *)
let eta_result st = function
  | ClauseHeads.Head_constant id, _ -> (
      match (Term.global st id).Term.definition with
      | Term.Constructor { Term.datatype; _ } -> Term.eta_record st datatype
      | _ -> false)
  | _ -> false

let returns_visible_constructor st count (clause : ClauseHeads.clause) =
  Term.tick st;
  clause.arity = count
  &&
  match clause.result with
  | ClauseHeads.Head_constant id -> (
      match Term.global st id with
      | {
       Term.sealed = false;
       definition = Term.Constructor { Term.datatype; _ };
       _;
      } ->
          (not (Term.global st datatype).sealed)
          && (Term.datatype_info st datatype).defined
      | _ -> false)
  | _ -> false

(* An eta record cannot be the ordinary constructor opposite
   this call. Require exact saturation and visible, fixed
   constructor results before trying the unique clause. *)
let disjoint_result st id count clauses other =
  match Eval.force st other with
  | Term.VCon (constructor, fields)
    when st.operand_capture = None
         && (not (Eval.rewriting_active st))
         && (not (Term.global st id).Term.sealed)
         && not (Term.global st constructor).Term.sealed ->
      let info = Term.constructor_info st constructor in
      (not (Term.global st info.Term.datatype).Term.sealed)
      && (not (Term.datatype_info st info.datatype).Term.record)
      && List.compare_length_with fields info.fields = 0
      && List.for_all
           (fun (_, clause) -> returns_visible_constructor st count clause)
           clauses
      && List.exists
           (fun (head, _) -> head = ClauseHeads.Head_constant constructor)
           clauses
  | _ -> false

(* Some clause can return the call itself, or an unknown head. *)
let can_return id clauses =
  List.exists
    (fun (head, _) ->
      head = ClauseHeads.Head_unknown || head = ClauseHeads.Head_constant id)
    clauses
