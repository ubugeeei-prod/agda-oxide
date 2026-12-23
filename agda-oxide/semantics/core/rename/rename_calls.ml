module Inverse = Rename_inverse

(* Under the identity a ready image usually costs less to copy. A
   projection can expose a large record computation on the next use,
   and reading a deferred image would demand it just to copy the call. *)
let prefer_identity id spine = function
  | Term.VPending p -> p.callee = id && p.arguments == spine
  | Term.VRigid (_, Term.EProj _ :: _) -> true
  | _ -> false

(* A wide checked application can hide a large proof even if the
   outer image is small. With a fresh inverse, its operands can
   share one bounded traversal of inner calls. *)
let prefer_name st id spine =
  st.Term.retain_calls && st.faces.path < 0 && st.operand_capture = None
  && (not (st.scope.reading_line || st.scope.reading_endpoint))
  && id >= 0
  && id < st.scope.completed_globals
  && List.compare_length_with spine 5 >= 0
  && List.compare_length_with spine 32 <= 0
  && (not (Eval.rewriting_active st))
  && not (Term.global st id).sealed

(* A section can return a partial application that no longer
   mentions the discarded parameters. Recheck the remaining
   arguments with the same scope and budget as a pruned family. *)
let retained_function st = function
  | Term.VDef (head, Term.EApp _ :: _) ->
      head >= 0 && head < Term.global_count st && Eval.awaits_arguments st head
  | _ -> false

let path_eliminator st id =
  id >= 0
  && id < Term.global_count st
  && (Term.global st id).Term.definition = Term.Primitive Term.Path_apply

(* Whether the image of a call can fit after its arguments did not. Outside
   lossy inference only path eliminators and projected variables are read:
   any other image raises [Exit]. *)
let reads_image st (inverse @ local) id spine result =
  match result with
  (* A retained path eliminator only folds its image. *)
  | _ when path_eliminator st id -> true
  | Term.VRigid (_, Term.EProj _ :: _) -> true
  | _
    when st.call_inference <> Term.Lossy
         || st.operand_capture <> None || Eval.rewriting_active st ->
      raise Exit
  | v when Inverse.family_projection st inverse v -> true
  | Term.VRigid (_, [ Term.EApp _ ]) -> true
  | Term.VLam _ when Inverse.composition result ->
      Term.tick st;
      true
  (* A reconstructed pair may have lost a level argument. *)
  | (Term.VRigid _ | Term.VDef _)
    when match inverse with Inverse.Eta_pair _ -> true | _ -> false ->
      true
  | Term.VRigid (x, []) -> (
      match spine with
      | Term.EApp { operand_raw = Term.VCon (_, [ _; first ]) } :: _ -> (
          match first.operand_raw with
          | Term.VRigid (y, []) -> x = y
          | _ -> false)
      | _ -> false)
  (* A section parameter may disappear from the result. *)
  | Term.VBlocked (head, Term.EApp _ :: _, blocker)
    when head >= 0 && (blocker = Term.undefined head || blocker = Term.rigid) ->
      true
  | Term.VRigid (_, Term.EApp _ :: rest) -> Inverse.projected_result st rest
  | Term.VCon (id, [ _; _ ])
    when id >= 0
         && id < Term.global_count st
         &&
         let info = Term.constructor_info st id in
         Term.eta_record st info.datatype
         || (not (Term.datatype_info st info.datatype).record)
            && info.fields = 2 ->
      true
  | Term.VCon (id, _) -> (
      match inverse with
      | Inverse.Eta_pair (_, _, pair) -> id = pair
      | _ -> false)
  | Term.VDef (head, Term.EApp _ :: _) when head >= 0 -> (
      match (Term.global st head).definition with
      | Term.Datatype data ->
          data.defined && (not data.record) && data.indices > 0
      | _ -> false)
  | _ -> false

(* A capture records each operand that it reads, and rewriting reads terms
   again, so both keep separate copies. *)
let shares_copies st =
  st.Term.operand_capture = None && not (Eval.rewriting_active st)

(* Whether the argument before this one is the same value. *)
let repeats st argument = function
  | Term.EApp next :: _ ->
      Eval.force_operand st next == argument && shares_copies st
  | _ -> false

let last_argument = function
  | Term.App (_, argument) -> argument
  | _ -> raise (Term.Internal "an application without its argument")
