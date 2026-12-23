module Operands = Eval_operands

(* A rule compares a captured function with a lambda by applying both to one
   fresh argument. These checks establish that the results differ, whatever
   the argument is. Each has a small bound of its own. *)

(* Whether the type ends in a universe. A relation can expose its final sort
   only after unfolding its type synonym. Open each parameter on a distinct
   local. *)
let rec lives_in_set (engine : Operands.engine) st fuel type_ =
  match engine.force st type_ with
  | Term.VPi (_, _, closure) when fuel > 0 ->
      Term.tick st;
      Term.enter st;
      let local = Term.VRigid (max_int - st.depth, []) in
      let type_ = engine.instantiate st closure local in
      let result = lives_in_set engine st (fuel - 1) type_ in
      st.depth <- st.depth - 1;
      result
  | Term.VSort (Term.VUniverse _) -> true
  | _ -> false

(* Whether [arg] is a constructor of [record] with a constructor of ordinary
   data inside. A fresh argument stays neutral under relevant record
   projections. A constructor at a non-record data field cannot be that
   projection. Restrict the observation to defined Set types and plain
   heads. *)
let constructs_data (engine : Operands.engine) st record arg =
  let remaining = ref 16 in
  let rec visit outer value =
    match engine.force st value with
    | Term.VCon (id, fields) when Term.rewrite_rules_for st id = [] ->
        let ctor = Term.constructor_info st id in
        let data = ctor.datatype in
        let info = Term.datatype_info st data in
        ((not outer) || data = record)
        && info.defined && ctor.fields <= !remaining
        && List.compare_length_with fields ctor.fields = 0
        && lives_in_set engine st 16 (Term.global st data).type_value
        && ((not info.record)
           || info.eta
              && Array.length info.projections = ctor.fields
              && inspect info (ctor.fields - 1) fields)
    | _ -> false
  and inspect (info : Term.datatype) field = function
    | [] -> false
    | _ when !remaining = 0 -> false
    | arg :: rest ->
        Term.tick st;
        decr remaining;
        (not (Term.irrelevant_field info field))
        && Term.rewrite_rules_for st info.projections.(field) = []
        && visit false (Operands.force_operand st arg)
        || inspect info (field - 1) rest
  in
  visit true (Operands.force_operand st arg)

(* A small term of applied names that ignores its innermost variable. *)
let rec ignores_argument st fuel = function
  | _ when fuel = 0 -> false
  | Term.Var index -> index > 0
  | Term.Def _ | Term.Con _ | Term.Lit _ -> true
  | Term.App (f, x) ->
      Term.tick st;
      ignores_argument st (fuel - 1) f && ignores_argument st (fuel - 1) x
  | _ -> false

(* The binder and domain that remain once [head] takes the captured
   [patterns], provided that it then returns plain data or a postulate. Open
   only nondependent results. A small structural check limits the work spent
   establishing independence. *)
let final_binder (engine : Operands.engine) st bound head patterns =
  let plain_result closure =
    match
      engine.force st
        (engine.instantiate st closure (Term.VDef (Term.erased, [])))
    with
    | Term.VDef (id, _) when id >= 0 -> (
        match (Term.global st id).definition with
        | Term.Datatype _ -> not (Term.eta_record st id)
        | Term.Axiom -> true
        | _ -> false)
    | _ -> false
  in
  let rec result type_ patterns =
    Term.tick st;
    match (engine.force st type_, patterns) with
    | ( Term.VPi (_, _, c),
        (Term.Rewrite_repeat (i, _) | Term.Rewrite_opaque_repeat (i, _)) :: rest
      ) ->
        result (engine.instantiate st c bound.(i)) rest
    | Term.VPi (binder, domain, c), []
      when ignores_argument st 8 c.body && plain_result c ->
        This (binder, domain)
    | _ -> Null
  in
  result (Term.global st head).type_value patterns

let is_local st = function
  | Term.EApp x -> (
      Term.tick st;
      match Operands.force_operand st x with
      | Term.VRigid (_, []) -> true
      | _ -> false)
  | Term.EProj _ -> false

(* The slot of the first split under plain binders, and the binders before
   it. *)
let rec first_split st count = function
  | Term.Bind tree when count < 16 ->
      Term.tick st;
      first_split st (count + 1) tree
  | Term.Split { slot; data; _ }
    when slot >= 0 && slot < count && not (Term.eta_record st data) ->
      #(slot, count)
  | _ -> #(-1, 0)

(* Whether [value] is stuck because a local decides its first split. *)
let rec stuck_on_local st fuel value =
  Term.tick st;
  match value with
  | Term.VRigid (_, []) -> true
  | Term.VBlocked (op, args, k)
    when k = Term.rigid && fuel > 0 && op >= 0
         && Term.rewrite_rules_for st op = []
         && List.compare_length_with args 16 <= 0
         && List.for_all (function Term.EApp _ -> true | _ -> false) args -> (
      match (Term.global st op).definition with
      | Term.Function
          {
            tree = Some tree;
            builtin = None | Some (Term.Nat_times | Term.Nat_plus);
            _;
          } -> (
          let arity = List.length args in
          let #(slot, count) = first_split st 0 tree in
          (* The slot counts from the start, even if more arguments follow
             in the spine. *)
          slot >= 0 && count <= arity
          &&
          match List.nth args (arity - 1 - slot) with
          | Term.EApp cell ->
              stuck_on_local st (fuel - 1) (Operands.force_operand st cell)
          | Term.EProj _ -> false)
      | _ -> false)
  | _ -> false

(* Whether the unary function [id] is stuck on [arg] for good. Such a split
   cannot expose the head of a rule. *)
let stuck_call st id arg =
  match (Term.global st id).definition with
  | Term.Function { tree = Some _; builtin = None; _ } -> (
      match Operands.force_operand st arg with
      | Term.VRigid (_, []) -> true
      | Term.VBlocked (op, (_ :: _ as args), k) as arg ->
          k = Term.rigid && op >= 0
          && Term.rewrite_rules_for st op = []
          && (List.for_all (is_local st) args || stuck_on_local st 4 arg)
      | _ -> false)
  | _ -> false
