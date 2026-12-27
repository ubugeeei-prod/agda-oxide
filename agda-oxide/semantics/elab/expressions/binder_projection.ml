(* A pattern binds a projection as a local definition. In
   lossy inference its type can be the index family of a large record.
   Keep the checked application and its parameters in that signature.
   An argument outside the telescope restarts ordinary readback. *)
let checked_family (core : Term.t) term type_ =
  match (term, type_) with
  | Term.Proj _, Term.VCall (id, Term.EApp _ :: _, _)
    when core.call_inference = Term.Lossy
         && core.faces.path < 0 && core.solution_trail = None
         && core.operand_capture = None
         && (not
               (core.scope.reading_line || core.scope.reading_endpoint
              || Eval.rewriting_active core))
         && id >= 0
         && id < core.scope.completed_globals
         && not (Term.global core id).sealed ->
      true
  | _ -> false

let lambda_pattern_type core level term type_ =
  if checked_family core term type_ then Eval.quote_let core level type_
  else Eval.quote_local Eval.quote core level type_
