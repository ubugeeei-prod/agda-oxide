(* Index only exposed metavariables. Follow straight-line binders here.
   The obligation pass still forces and checks each solution in context. *)
let rigid_solution (core : Term.t) id spine =
  let rec arguments fuel count = function
    | _ when fuel = 0 -> false
    | [] -> solved fuel count id
    | Term.EApp _ :: rest -> arguments (fuel - 1) (count + 1) rest
    | Term.EProj _ :: _ -> false
  and solved fuel count meta =
    match core.metas.(meta).Term.solution with
    | Some (Term.VLam (_, body)) ->
        count = 0 || head (fuel - 1) (count - 1) body.body
    | _ -> false
  and head fuel count = function
    | _ when fuel = 0 -> false
    | Term.App (fn, _) -> head (fuel - 1) (count + 1) fn
    | Term.Lam (_, body) -> count = 0 || head (fuel - 1) (count - 1) body
    | Term.Con _ -> true
    | Term.Meta meta -> solved fuel count meta
    | Term.Def fn when fn >= 0 -> (
        match (Term.global core fn).definition with
        | Term.Function { tree = Some tree; constant = None; builtin = None } ->
            clause (fuel - 1) count tree
        | _ -> false)
    | _ -> false
  and clause fuel count = function
    | _ when fuel = 0 -> false
    | Term.Bind tree -> count = 0 || clause (fuel - 1) (count - 1) tree
    | Term.Body body -> head (fuel - 1) count body
    | _ -> false
  in
  arguments 64 0 spine

let rigid_for_index (core : Term.t) id spine =
  (core.call_inference = Term.Lossy
  || core.call_inference = Term.Unique
     && core.retain_calls && core.faces.path < 0)
  && core.operand_capture = None
  && Term.meta_solved core id
  && (not (Eval.rewriting_active core))
  && rigid_solution core id spine
