module Operands = Eval_operands
module Tags = Eval_tags

(* The datatype and branches of a with-function that observes its third
   argument, the result of the with-expression. Prefix bindings can
   reconstruct patterns but cannot select a branch. *)
let observed_branches st fn =
  let rec skip n = function
    | Term.Bound ((Term.Var _ | Term.App (Term.Con _, Term.Var _)), t)
      when n > 0 ->
        Term.tick st;
        skip (n - 1) t
    | Term.Split { slot = 2; data; branches; _ } ->
        ignore (Tags.ordinary st data);
        (data, branches)
    | _ -> raise Tags.Unknown
  in
  match Tags.root st fn with
  | Term.Bind (Term.Bind (Term.Bind t)) -> skip 16 t
  | _ -> raise Tags.Unknown

(* The branch that a constructor [c] of [data] with at most eight [fields]
   selects. *)
let select_branch st data branches c fields =
  let info = Term.constructor_info st c in
  Tags.require
    (info.Term.datatype = data
    && (not (Term.global st data).Term.sealed)
    && not (Term.global st c).Term.sealed);
  match Iarray.get branches info.ordinal with
  | Some (n, tree)
    when n = info.fields && n <= 8 && List.compare_length_with fields n = 0 ->
      tree
  | _ -> raise Tags.Unknown

(* The constructor of [result] that a call returns, where the call has
   reached [tree] in [env] with [arguments] still to bind. *)
let rec trace (engine : Operands.engine) st depth result env size arguments tree
    =
  if depth = 0 then raise Tags.Unknown;
  Term.tick st;
  match (tree, arguments) with
  | Term.Bind tree, a :: rest ->
      trace engine st (depth - 1) result
        ({ Term.operand_raw = a } :: env)
        (size + 1) rest tree
  | Term.Bound (Term.Var i, tree), _ ->
      trace engine st (depth - 1) result (Term.lookup env i :: env) (size + 1)
        arguments tree
  | Term.Split { slot; data; branches; _ }, _ -> (
      let scrutinee = Operands.read_cell st env (size - 1 - slot) in
      match engine.force st scrutinee with
      | Term.VCon (c, fields) ->
          let tree = select_branch st data branches c fields in
          trace engine st (depth - 1) result
            (Operands.push_fields fields env)
            (size + List.length fields)
            arguments tree
      | _ -> raise Tags.Unknown)
  | Term.Body body, [] -> trace_body engine st depth result env body
  | _ -> raise Tags.Unknown

and trace_body engine st depth result env = function
  | Term.App (Term.Con c, _)
    when (Term.constructor_info st c).Term.datatype = result
         && (Term.constructor_info st c).Term.fields = 1
         && not (Term.global st c).Term.sealed ->
      c
  (* A nested observer can change the tag while wrapping the proof. *)
  | Term.App
      ( Term.App (Term.App (Term.Def map, Term.Var _), Term.Var _),
        Term.App (Term.App (Term.Def fn, Term.Var a), Term.Var b) ) ->
      let data, branches = observed_branches st map in
      let arguments =
        [ Operands.read_cell st env a; Operands.read_cell st env b ]
      in
      let tree = Tags.root st fn in
      let c = trace engine st (depth - 1) data [] 0 arguments tree in
      Tags.select ~through_apply:true st data branches c 0 result
  (* Preserve the evaluation order of two explicit decisions. Both
     are real values. A blocked decision leaves normal reduction in charge. *)
  | Term.App
      ( Term.App
          ( Term.App (Term.App (Term.Def fn, Term.Var a), Term.Var b),
            (Term.App (Term.App (Term.Def _, Term.Var _), Term.Var _) as l) ),
        (Term.App (Term.App (Term.Def _, Term.Var _), Term.Var _) as r) ) ->
      let right = engine.eval st env r in
      let left = engine.eval st env l in
      let arguments =
        [
          Operands.read_cell st env a; Operands.read_cell st env b; left; right;
        ]
      in
      trace engine st (depth - 1) result [] 0 arguments (Tags.root st fn)
  | _ -> raise Tags.Unknown

(* When a with-function only observes a constructor, computing each
   discarded field can normalize a proof proportional to a large literal.
   Trace checked binary calls to a point, then read the selected branch.
   No partial constructor or placeholder field escapes this traversal. *)
let observe_binary_call (engine : Operands.engine) st observer producer x y =
  try
    let data, branches = observed_branches st observer in
    match Tags.target st 3 (Term.global st observer).Term.type_ with
    | Term.Def d ->
        let output = Tags.ordinary st d in
        Tags.require (output.Term.parameters = 0 && output.indices = 0);
        let c = trace engine st 48 data [] 0 [ x; y ] (Tags.root st producer) in
        let result = Tags.select st data branches c 0 d in
        Tags.require ((Term.constructor_info st result).Term.fields = 0);
        This (engine.eval st [] (Term.Con result))
    | _ -> Null
  with Tags.Unknown -> Null
