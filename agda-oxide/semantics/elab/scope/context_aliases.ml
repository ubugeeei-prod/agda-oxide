(* A family parameter can be applied to a large derived structure.
   A checked alias applied only to variables gives an upper bound on
   its dependencies. Retain every argument, including unused ones. *)
let rigid (core : Term.t) limit = function
  | Term.VCall (id, (_ :: _ as args), Term.VRigid (_, _ :: _)) ->
      core.call_inference = Term.Lossy
      && core.retain_calls && core.faces.path < 0
      && core.operand_capture = None
      && id >= 0
      && id < Term.global_count core
      && (not
            ((Term.global core id).sealed || core.scope.reading_line
           || core.scope.reading_endpoint || Eval.rewriting_active core))
      && List.compare_length_with args 32 <= 0
      && List.for_all
           (function
             | Term.EApp { operand_raw = Term.VRigid (i, []) } ->
                 Term.tick core;
                 i >= 0 && i < limit
             | _ -> false)
           args
  | _ -> false

(* A later split can replace an argument of an earlier solution.
   Retain the call only while every argument still denotes itself. *)
let unchanged core level env bound binders value =
  level <= 64 && rigid core level value
  &&
  match value with
  | Term.VCall (_, args, _) ->
      List.for_all
        (function
          | Term.EApp { operand_raw = Term.VRigid (i, []) } -> (
              let index = level - 1 - i in
              let binder : Term.binder = List.nth binders index in
              List.nth bound index
              && (not (binder.erased || binder.irrelevant))
              &&
              match (List.nth env index).Term.operand_raw with
              | Term.VRigid (j, []) -> i = j
              | _ -> false)
          | _ -> false)
        args
  | _ -> false

(* The constructor for a reflexive equation carries the solved field. *)
let renew ~shared core level env bound binders cell =
  let value = Eval.force_operand core cell in
  let argument =
    match value with
    | Term.VCon (_, [ { Term.operand_raw = argument } ]) -> argument
    | _ -> value
  in
  if unchanged core level env bound binders argument then cell
  else
    {
      Term.operand_raw =
        Eval.eval core env (Eval.quote_slot shared core level value);
    }
