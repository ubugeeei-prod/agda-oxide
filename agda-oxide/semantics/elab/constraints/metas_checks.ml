include Metas_erasure

(* A later constructor or record field can still constrain a header. *)
let rec has_open_meta (e : Session.state) first limit =
  first < limit
  &&
  (Term.tick e.core;
   if Term.meta_solved e.core first || Term.meta_frozen e.core first then
     has_open_meta e (first + 1) limit
   else true)

let projected (e : Session.state) meta =
  List.exists
    (fun (equation : Term.postponed) ->
      Term.tick e.core;
      let projects value =
        match Eval.force e.core value with
        | Term.VFlex (found, spine) ->
            Int.equal found meta
            && List.exists
                 (function Term.EProj _ -> true | Term.EApp _ -> false)
                 spine
        | _ -> false
      in
      projects equation.left || projects equation.right)
    (Term.postponed e.core)

(* Clause inversion can put an untyped function metavariable beneath
   several data constructors. Its first projection can appear on a
   later equation retry. Bound the search on shared values. *)
let untyped_field (e : Session.state) covered value =
  Term.postponed e.core <> []
  &&
  let remaining = ref 32 in
  let rec visit value =
    decr remaining;
    Term.tick e.core;
    match Eval.force e.core value with
    | Term.VFlex (meta, spine) ->
        (not (Hashtbl.mem covered meta))
        && List.for_all
             (function Term.EApp _ -> true | Term.EProj _ -> false)
             spine
    | Term.VCon (_, fields) -> scan fields
    | _ -> false
  and scan = function
    | [] -> false
    | field :: rest ->
        !remaining > 0 && (visit (Eval.force_operand e.core field) || scan rest)
  in
  visit value

(* A data constructor has no type to recover through Session.type_of,
   even after its fields are solved. Field obligations for projected
   metas are collected separately. Leave erasure and the final check
   of every open metavariable to their independent passes. *)
let may_refine_solution e = function
  | Term.VCon (id, _)
    when e.Session.core.operand_capture = None
         && not (Eval.rewriting_active e.core) -> (
      let constructor = Session.constructor_of e id in
      match Session.datatype_of e constructor.Term.datatype with
      | Some { Term.record = false; defined = true; _ } -> false
      | _ -> true)
  | _ -> true

let function_clause e ctx blocker family =
  Metas_function_clause.infer
    ~expect:(fun token meta type_ ->
      Metas_creation.expect_meta_type e ctx token meta type_)
    e ctx blocker family

let unsolved_argument e token =
  Session.fail e token
    "unsolved metavariable: this implicit argument cannot be inferred"

(* A helper in a signature can expand an earlier implicit record into
   fresh field metavariables. Like a nested definition, it checks its own
   holes while the enclosing declaration checks the inherited ones. *)
let unsolved e first limit =
  let inherited meta =
    let birth = Term.meta_birth e.Session.core meta in
    birth < first
    && (e.nesting > 0
       ||
       match e.generalizing with
       | Some scope -> birth >= scope.mark
       | None -> false)
  in
  for meta = first to limit - 1 do
    if
      not
        (Term.meta_solved e.Session.core meta
        || Term.meta_frozen e.core meta
        || (match e.cumulative_mutual with
           | Some start ->
               Term.meta_birth e.core meta >= start
               && Unify.default_level_arity e.core meta >= 0
           | None -> false)
        || inherited meta)
    then unsolved_argument e (Term.meta_origin e.core meta)
  done

let check_solution_erasure e obligation solution =
  let ctx = obligation.Session.obligation_ctx in
  try check_runtime_solution e obligation solution with
  | Erased_variable -> unsolved_argument e obligation.obligation_token
  | Erased_head ->
      Session.fail e obligation.obligation_token
        (Printf.sprintf
           "[MetaErasedSolution] Cannot instantiate a run-time metavariable to \
            %s because the solution uses an erased definition"
           (Session.show e ctx solution))

let finish_solution_erasure e obligation =
  let solution = obligation.Session.obligation_meta in
  match check_solution_erasure e obligation solution with
  | Usable -> ()
  | Waiting ->
      Session.fail e obligation.obligation_token
        "cannot determine the erasure of this metavariable solution"
  | Erasure_constraint ->
      let message =
        if obligation.obligation_irrelevant then
          "unsolved metavariable: the solution uses an erased definition"
        else
          Printf.sprintf
            "[UnsolvedConstraints] Cannot solve erasure constraint: the \
             solution %s uses an erased definition"
            (Session.show e obligation.obligation_ctx solution)
      in
      Session.fail e obligation.obligation_token message
