(* Read refined pairs in a context. A nested pair [(a , b , c)] is a chain of
   constructors, whose operands are listed with the last field first. *)

type scope = {
  core : Term.t;
  level : int;
  env : Term.operand list;
  bound : bool list;
}

(* A slot whose value is now a pair. [variable] still stands for the whole. *)
type pair = { slot : int; variable : Term.term; constructor : int }

let head first term = Term.Proj (term, 0, first)
let tail second term = Term.Proj (term, 1, second)

(* Neither captured operands nor rewriting can change what a slot reads. *)
let is_plain (core : Term.t) =
  core.operand_capture = None && not (Eval.rewriting_active core)

(* Find the first relevant projection paired with [second] under eta. *)
let pair_first (core : Term.t) constructor second =
  let data = (Term.constructor_info core constructor).datatype in
  match (Term.global core data).definition with
  | Datatype
      {
        record = true;
        eta = true;
        defined = true;
        projections = [| first; last |];
        irrelevant = [| false; false |];
        _;
      }
    when last = second ->
      Some first
  | _ -> None

let is_pair core constructor ~first ~second =
  pair_first core constructor second = Some first

let eta_pair core constructor second =
  Option.is_some (pair_first core constructor second)

(* Whether [slot] is an argument of a new metavariable. *)
let is_bound scope slot =
  slot >= 0 && slot < scope.level
  &&
  (Term.charge scope.core (scope.level - slot);
   List.nth scope.bound (scope.level - 1 - slot))

(* Whether [slot] is an argument that still stands for itself. *)
let is_unrefined scope slot =
  is_bound scope slot
  &&
  match (List.nth scope.env (scope.level - 1 - slot)).operand_raw with
  | VRigid (level, []) -> level = slot
  | _ -> false

(* Whether a spine takes the tail exactly [count] times. *)
let rec tail_path core second count (spine : Term.elim list) =
  match spine with
  | [] -> count = 0
  | EProj (1, projection) :: rest when projection = second && count > 0 ->
      Term.tick core;
      tail_path core second (count - 1) rest
  | _ -> false

(* Only a separate argument for the exact projection can supply
   a copied head. Passing its owner does not establish this. *)
let rec supplied_head core index first (term : Term.term) =
  match term with
  | App (fn, argument) ->
      Term.tick core;
      (match argument with
      | Proj (Var variable, 0, projection) ->
          variable = index && projection = first
      | _ -> false)
      || supplied_head core index first fn
  | _ -> false
