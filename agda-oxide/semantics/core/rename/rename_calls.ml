module Inverse = Rename_inverse

(* No larger name is kept, and no more nodes are counted. *)
let counted_nodes = 4096

(* [left] less the nodes of [value], down to about zero. Nothing is computed
   or unfolded. A binder counts as a few nodes. *)
let rec less_value left (value : Term.value) =
  if left <= 0 then left
  else
    match value with
    | Term.VRigid (_, spine)
    | Term.VDef (_, spine)
    | Term.VFlex (_, spine)
    | Term.VBlocked (_, spine, _)
    | Term.VCall (_, spine, _) ->
        less_spine (left - 1) spine
    | Term.VCon (_, fields) ->
        List.fold_left
          (fun left (field : Term.operand) -> less_value left field.operand_raw)
          (left - 1) fields
    | Term.VLam _ | Term.VPi _ -> left - 5
    | _ -> left - 1

and less_spine left = function
  | [] -> left
  | Term.EApp argument :: rest ->
      less_spine (less_value left argument.operand_raw) rest
  | Term.EProj _ :: rest -> less_spine (left - 1) rest

(* Keeping a name saves work only when it is no larger than its image. A
   larger name is read and evaluated again at every use. One step pays for
   eight nodes. An image of [least] nodes or fewer is read as well. Decision
   3858. *)
let no_larger ~least st spine image =
  let name = counted_nodes - less_spine (counted_nodes - 1) spine in
  Term.charge st ((name + max name least) / 8);
  name < counted_nodes && less_value (max name least) image <= 0

(* Steps for computing the image of a call retained in unique mode. *)
let unfolded_budget = 8192

(* The image is read when the name does not stay, so compute a deferred one
   to compare it. [Null] if that takes more steps than the read would get. *)
let computed st id spine = function
  | Term.VPending _ as image -> (
      let depth = st.Term.depth and saved = st.fuel in
      let limit = min saved unfolded_budget in
      st.fuel <- limit;
      match Eval.resolve_call st (Term.VCall (id, spine, image)) with
      | Term.VCall (_, _, image) ->
          st.fuel <- saved - (limit - st.fuel);
          This image
      | _ -> raise (Term.Internal "a call without its image")
      | exception Term.Resource_exhausted Term.Steps when saved > limit ->
          st.fuel <- saved - limit;
          st.depth <- depth;
          Null
      | exception error ->
          st.fuel <- saved - (limit - st.fuel);
          raise error)
  | image -> This image

(* Whether to try the name before the image. Under the identity a ready image
   usually costs less to copy, except a projection, which can expose a large
   record computation on the next use. Under a sparse inverse, copy an image
   that was computed just now unless it is large: its copy sheds the variables
   that the pattern leaves out. *)
let prefer_smaller st ~identity id spine image =
  match (image, computed st id spine image) with
  | _, Null -> true
  | Term.VPending _, This image ->
      let least = if identity then 0 else counted_nodes in
      no_larger ~least st spine image
  | Term.VRigid (_, Term.EProj _ :: _), This image ->
      no_larger ~least:0 st spine image
  | _, This image -> (not identity) && no_larger ~least:0 st spine image

(* A wide checked application can hide a large proof. With a fresh
   inverse, its operands can share one bounded traversal of inner calls. *)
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
