module Arguments = Unify_arguments
module Spines = Unify_spines
module Trials = Unify_trials

(* An equation under [λ i → f i] can leave i outside the scope
   of a constant family. Retry the whole comparison at the unique
   inhabitant only when both final arguments have that domain. *)
let domain st entry prefix =
  match Spines.applied_type st entry prefix with
  | Term.VPi (_, type_, _) -> (
      match Eval.force st type_ with
      | Term.VPi
          ( { visibility = Term.Explicit; irrelevant = false; erased = false; _ },
            domain,
            _ ) -> (
          match Eval.force st domain with
          | Term.VDef (id, _) as record when id >= 0 && Term.eta_record st id ->
              record
          | _ -> raise Term.Mismatch)
      | _ -> raise Term.Mismatch)
  | _ -> raise Term.Mismatch

(* Use only closed constructor trees. A record with an irrelevant
   field can be subsingleton without supplying a usable inhabitant. *)
let rec constructors st term =
  Term.tick st;
  match term with
  | Term.Con _ -> true
  | Term.App (f, x) ->
      Term.enter st;
      let result = constructors st f && constructors st x in
      st.Term.depth <- st.depth - 1;
      result
  | _ -> false

let delayed level (q : Term.postponed) =
  q.level = level + 1
  && (not q.guarded)
  &&
  match (q.left, q.right) with
  | Term.VFlex _, Term.VRigid _ | Term.VRigid _, Term.VFlex _ -> true
  | _ -> false

let retry (engine : Spines.engine) st level id left right before =
  match (st.Term.postponed, left, right) with
  | q :: tail, Term.EApp a :: xs, Term.EApp b :: ys
    when delayed level q
         && (tail == before
            ||
            match tail with
            | r :: rest -> rest == before && delayed level r
            | _ -> false)
         && st.operand_capture = None
         && (not (Eval.rewriting_active st))
         && List.compare_length_with xs 32 <= 0
         && List.compare_length_with ys 32 <= 0 -> (
      match (Eval.force_operand st a, Eval.force_operand st b) with
      | (Term.VLam _ as f), (Term.VLam _ as g) ->
          let entry = Term.global st id in
          let check () =
            let input = domain st entry xs in
            match Arguments.singleton_term st level input with
            | Some term
              when constructors st term
                   && engine.same st level input (domain st entry ys) ->
                engine.unify_spine st Spines.Solve level xs ys;
                let value = Eval.eval st [] term in
                engine.unify_argument st Spines.Solve level
                  (Eval.apply st f value) (Eval.apply st g value)
            | _ -> raise Term.Mismatch
          in
          if Trials.trial ~commit:true st check = Trials.Fits then
            st.postponed <- before
      | _ -> ())
  | _ -> ()
