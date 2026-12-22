(* Read a value back as the solution of a metavariable applied to its whole
   context. *)

(* The steps a long blocked application may spend in the renamer. *)
let rename_budget = 1 lsl 20

(* Renaming a finished value spends no steps, even where it repeats a shared
   subterm. The nodes that its expansion may visit are counted beforehand. *)
let expansion_limit = 1 lsl 16

(* Whether the tree under [value], without sharing, fits in the limit. A call
   counts its arguments, since the renamer bounds the image by itself. *)
let expands_within limit value =
  let remaining = ref limit in
  let rec visit value =
    !remaining > 0
    &&
    (decr remaining;
     match value with
     | Term.VRigid (_, spine)
     | Term.VFlex (_, spine)
     | Term.VDef (_, spine)
     | Term.VField_transport (_, spine)
     | Term.VBlocked (_, spine, _)
     | Term.VCall (_, spine, _) ->
         List.for_all
           (function
             | Term.EApp cell -> visit cell.Term.operand_raw
             | Term.EProj _ -> true)
           spine
     | Term.VCon (_, cells) -> List.for_all operand cells
     | Term.VLam (_, closure) -> List.for_all operand closure.Term.env
     | Term.VPi (_, domain, closure) ->
         visit domain && List.for_all operand closure.env
     | Term.VPending _ | Term.VSort _ | Term.VLit _ | Term.VLevel _ -> true)
  and operand cell = visit cell.Term.operand_raw in
  visit value

let long_blocked st value =
  st.Term.call_inference = Term.Unique
  && st.faces.path < 0 && st.operand_capture = None
  && (not (Eval.rewriting_active st))
  &&
  match value with
  | Term.VBlocked (_, spine, _) -> List.compare_length_with spine 8 >= 0
  | _ -> false

(* Renaming keeps the calls in a solution, and later comparisons can decide
   those by their arguments. Expanding the same proof many times can also
   exhaust it. Try it first within a budget. The steps of an abandoned
   attempt stay charged, and a solution it refuses is refused. *)
let bounded_rename st meta level value =
  let saved = st.Term.fuel and depth = st.depth in
  if
    saved <= rename_budget
    || (not (long_blocked st value))
    || not (expands_within expansion_limit value)
  then Null
  else (
    st.fuel <- rename_budget;
    let settle () = st.fuel <- saved - (rename_budget - st.fuel) in
    match Rename.rename_full st meta level value with
    | body ->
        settle ();
        This body
    | exception Term.Resource_exhausted Term.Steps ->
        st.fuel <- saved - rename_budget;
        st.depth <- depth;
        Null
    | exception error ->
        settle ();
        raise error)

let full_body st meta level value =
  match bounded_rename st meta level value with
  | This body -> body
  | Null -> (
      match Eval.quote_full_solution st meta level value with
      | This body -> body
      | Null -> Rename.rename_full st meta level value)
