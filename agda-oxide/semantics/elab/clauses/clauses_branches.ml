module Literal_cases = Clauses_refinement.Literal_cases

let require_literal_type = Clauses_refinement.require_literal_type

exception Undecided_split = Clauses_proof_elimination.Undecided_split

let mark_inexact, erased_split, aliases, refresh_target =
  Clauses_proof_elimination.(mark_inexact, erased_split, aliases, refresh_target)

module Split = Clauses_proof_elimination

type compiler =
  ?before_index:bool -> Session.state -> Session.problem -> Term.tree

(* Refuse a match on a literal that the variable's binding does not allow. *)
let check_literal_split e (p : Session.problem) variable token =
  let binder = Context.slot_binder p.ctx variable in
  if variable < p.flexible then
    Session.fail e token
      "cannot match on a variable that is bound outside this definition";
  if binder.Term.irrelevant && e.Session.erasing = 0 then
    Session.fail e token "cannot match on an irrelevant argument";
  if binder.flat then
    Clauses_refinement.require_flat_split e p.ctx variable token;
  if binder.erased && e.compile_time = 0 && not (erased_split e p variable) then
    Session.unsupported e token "a match on an erased argument"

(* The literal that a clause matches the variable against. *)
let row_literal e (p : Session.problem) ~owns (row : Session.row) =
  let rec find = function
    | [] -> None
    | (pattern, slot) :: rest -> (
        Term.tick e.Session.core;
        match pattern with
        | Session.P_literal (literal, token) when owns slot ->
            require_literal_type e p.ctx slot literal token;
            Some literal
        | _ -> find rest)
  in
  find row.active

(* The clauses of each literal, and the clauses without one. Both are numbered
   by position. Those of a literal are in reverse order. *)
let group_by_literal e (p : Session.problem) variable =
  let owns = aliases e p variable in
  let add (index, cases, fallback) row =
    Term.tick e.Session.core;
    let entry = (index, row) in
    match row_literal e p ~owns row with
    | None -> (index + 1, cases, entry :: fallback)
    | Some literal ->
        let extend rows = Some (entry :: Option.value rows ~default:[]) in
        (index + 1, Literal_cases.update literal extend cases, fallback)
  in
  let _, cases, fallback =
    List.fold_left add (0, Literal_cases.of_list [], []) p.rows
  in
  (Literal_cases.bindings cases, List.rev fallback)

let split_literal ~(compile : compiler) e (p : Session.problem) variable token =
  (* Agda does not track the literals that a dot pattern excludes, so its
     exactness and reachability differ from this case tree there. *)
  if List.exists (fun (row : Session.row) -> row.dots <> []) p.rows then (
    Session.undecided e token CoverageNoExactSplit;
    Session.undecided e token UnreachableClauses);
  check_literal_split e p variable token;
  let cases, fallback = group_by_literal e p variable in
  let by_position (left, _) (right, _) =
    Term.tick e.Session.core;
    Int.compare left right
  in
  let branch (literal, rows) =
    Term.tick e.core;
    let rows = List.map snd (List.merge by_position (List.rev rows) fallback) in
    let rows = mark_inexact e p.ctx variable rows in
    let ctx =
      Session.refine e p.ctx ~flexible:p.flexible variable (Term.VLit literal)
    in
    let target = refresh_target e ctx p.target in
    (literal, compile e { p with Session.ctx; Session.rows; Session.target })
  in
  let cases = Iarray.of_list (List.map branch cases) in
  let fallback = compile e { p with Session.rows = List.map snd fallback } in
  Term.Split_literal { slot = variable; cases; fallback }

(* The remaining type of the problem. Let arguments are lambda binders. As for
   a checked lambda, the next unnamed argument can determine a missing Pi. *)
let next_target e (p : Session.problem) (first : Session.row) =
  match (Eval.force e.Session.core p.target, first.rest) with
  | ( (Term.VFlex _ as target),
      {
        Session.argument = None;
        Session.pattern = (Session.P_var _ | Session.P_wild) as pattern;
        Session.visibility;
        Session.origin;
      }
      :: _ )
    when first.trailing = Session.Let_binding ->
      let name =
        match pattern with Session.P_var (name, _) -> name | _ -> "_"
      in
      let binder = { (Term.explicit name) with Term.visibility } in
      Option.value
        (Metas.refine_to_function e p.ctx origin binder target)
        ~default:target
  | target, _ -> target

(* Match the next argument, bound as [slot], against a clause. *)
let take_argument e (p : Session.problem) binder slot (row : Session.row) =
  match row.rest with
  | pattern :: rest
    when Patterns.matches_argument binder pattern.Session.visibility
           pattern.argument ->
      Patterns.absorb { row with Session.rest } (pattern.pattern, slot)
  | _ when binder.Term.visibility <> Term.Explicit -> row
  | [] -> (
      match row.trailing with
      | Session.As_written | Session.Let_binding ->
          {
            row with
            Session.trailing =
              Session.Forward { first_slot = slot; expected = p.target };
          }
      | Session.Forward _ -> row)
  | pattern :: _ ->
      Session.fail e pattern.Session.origin "unexpected hidden argument pattern"

(* The clause has a pattern, but [target] takes no argument. *)
let refuse_argument e (p : Session.problem) (first : Session.row) token target =
  match first.rest with
  | {
      Session.visibility = Term.Implicit | Term.Instance;
      Session.argument = Some _;
      _;
    }
    :: _ ->
      Session.fail e token "unexpected hidden argument pattern"
  | _ ->
      Session.fail e token
        ("too many arguments: the remaining type is "
        ^ Session.show e p.ctx target)

let rec introduce ~(compile : compiler) ?(before_index = false) e
    (p : Session.problem) (first : Session.row) =
  match next_target e p first with
  | Term.VBlocked (_, _, blocker)
    when blocker >= 0 && Instances.resolve_blocker e blocker ->
      (* An instance can compute the next binder of a pattern lambda.
         The expected result may determine the selected instance's fresh
         parameters. Replay its equations before inspecting the pattern. *)
      Term.tick e.Session.core;
      if Term.postponed e.core <> [] then Metas.retry_equations e;
      introduce ~compile e p first
  | Term.VPi (binder, domain, closure) ->
      let slot = p.ctx.level in
      let ctx =
        Clauses_refinement.bind_argument e.core p first binder domain closure
      in
      let target = Eval.instantiate e.core closure (Term.VRigid (slot, [])) in
      let rows = List.map (take_argument e p binder slot) p.rows in
      let exposed =
        {
          Session.exposed_slot = slot;
          Session.exposed_visibility = binder.visibility;
          Session.exposed_name = binder.name;
          retained_at = None;
        }
      in
      Term.Bind
        (compile ~before_index e
           {
             p with
             Session.ctx;
             Session.target;
             Session.rows;
             Session.exposed = exposed :: p.exposed;
           })
  | target -> (
      let token =
        match first.rest with
        | pattern :: _ -> pattern.Session.origin
        | [] -> first.rhs.node.token
      in
      match Session.path_type e target with
      | Some (_, family, x, y) -> path_slot ~compile e p token family x y
      | None -> refuse_argument e p first token target)

(* A clause pattern beyond the arguments of a path type binds an interval
   variable, as upstream's interval patterns do. Every clause must bind it,
   and each body is checked against the endpoints. *)
and path_slot ~(compile : compiler) e p token family x y =
  let interval = Session.interval_type e token in
  let slot = p.Session.ctx.level in
  let rows =
    List.map
      (fun (row : Session.row) ->
        match row.rest with
        | pattern :: rest
          when pattern.Session.visibility = Term.Explicit
               && pattern.argument = None ->
            Patterns.absorb { row with Session.rest } (pattern.pattern, slot)
        | _ ->
            Session.unsupported e token
              "a path defined by clauses that do not all bind its interval \
               variable")
      p.rows
  in
  let ctx = Session.bind e p.ctx "" (Term.explicit "") interval in
  let exposed =
    {
      Session.exposed_slot = slot;
      Session.exposed_visibility = Term.Explicit;
      Session.exposed_name = "";
      retained_at = None;
    }
  in
  Term.Bind
    (compile e
       {
         p with
         Session.ctx;
         Session.target =
           Eval.apply e.Session.core family (Term.VRigid (slot, []));
         Session.rows;
         Session.exposed = exposed :: p.exposed;
         Session.boundaries = Split.path_boundary slot x y :: p.boundaries;
       })

(* The names that the patterns of a clause bind, matched or not yet. *)
let row_variables (row : Session.row) =
  let rec pattern names = function
    | Session.P_var (name, _) -> name :: names
    | Session.P_as (name, _, inner) -> pattern (name :: names) inner
    | Session.P_con (_, arguments, _) | Session.P_forced (_, arguments, _) ->
        List.fold_left argument names arguments
    | Session.P_wild | Session.P_literal _ | Session.P_dot _
    | Session.P_absurd _ ->
        names
  and argument names (arg : Session.arg_pattern) = pattern names arg.pattern in
  let names =
    List.map (fun (binding : Session.binding) -> binding.name) row.bindings
  in
  let names =
    List.fold_left (fun names (p, _) -> pattern names p) names row.active
  in
  List.fold_left argument names row.rest

(* Agda scope checks the right-hand side of an absurd clause, warns that it
   should be omitted, and ignores it. *)
let absurd_clause e (p : Session.problem) (row : Session.row) token =
  let node = row.rhs.node in
  if
    node.Session.where_ <> None
    || node.rewrites <> [] || node.using_ <> [] || node.withs <> []
  then
    Session.unsupported e token "an absurd clause with auxiliary declarations";
  match node.body with
  | None -> ()
  | Some body ->
      if Heads.scope_only e p.ctx (row_variables row) body then
        Session.warn e body.first AbsurdPatternRequiresAbsentRHS
          "The right-hand side must be omitted if there is an absurd pattern, \
           () or {}, in the left-hand side."
      else
        Session.unsupported e body.first
          "the right-hand side of an absurd clause in this form"

let rec absurd_field ~(compile : compiler) e (p : Session.problem)
    (row : Session.row) slot token =
  absurd_clause e p row token;
  if not (Indices.uninhabited e p slot) then
    raise
      (Undecided_split
         ( token,
           "this pattern is not absurd: the type "
           ^ Session.show e p.ctx (Context.slot_type p.ctx slot)
           ^ " is not known to be empty" ));
  other_absurd_patterns ~compile e p row token;
  Term.Unreachable

(* Agda checks every pattern of an absurd clause on its own: each absurd
   pattern needs an empty type and each constructor pattern a possible case.
   In the case tree an absurd pattern only closes the clause.
   [check_absurd_clauses] continues each absurd clause alone from the root
   in [Absurd_rest] mode, where a missing case is unreachable and this
   function continues the clause past each absurd pattern. *)
and other_absurd_patterns ~(compile : compiler) e p (row : Session.row) token =
  let rec constrains = function
    | Session.P_absurd absurd -> absurd <> token
    | Session.P_con _ | Session.P_forced _ | Session.P_literal _ -> true
    | Session.P_as (_, _, pattern) -> constrains pattern
    | Session.P_var _ | Session.P_wild | Session.P_dot _ -> false
  in
  if
    (match e.Session.clause_mode with
    | Session.Absurd_rest _ -> true
    | _ -> false)
    && (List.exists (fun (pattern, _) -> constrains pattern) row.active
       || List.exists
            (fun (argument : Session.arg_pattern) ->
              constrains argument.pattern)
            row.rest)
  then (
    let active =
      List.filter
        (fun (pattern, _) ->
          match pattern with
          | Session.P_absurd absurd -> absurd <> token
          | _ -> true)
        row.active
    in
    let outer = e.clause_mode in
    e.clause_mode <- Session.Absurd_rest p.Session.owner;
    Fun.protect
      ~finally:(fun () -> e.clause_mode <- outer)
      (fun () ->
        ignore
          (compile e { p with Session.rows = [ { row with Session.active } ] })))
  else row.rhs.node.used <- true

(* In [refl] at [p .fst .snd ≡ q .snd .fst], solving either
   projected field in isolation can lose the sibling fields needed
   later. Expose a flexible eta record by the ordinary record split
   before checking the equality. Prefer the longer projection chain.
   The split replaces one neutral source by its constructor. *)
let projection_source e (p : Session.problem) variable =
  match Eval.force e.Session.core (Context.slot_type p.ctx variable) with
  | Term.VDef (id, Term.EApp right :: Term.EApp left :: _)
    when Session.builtin e "EQUALITY" = Some id -> (
      let available = Clauses_refinement.available_pair e p variable in
      let read operand =
        Eval.force e.core (Eval.force_operand e.core operand)
      in
      let projected = function
        | [ Term.EProj _ ]
        | [ Term.EProj _; Term.EProj _ ]
        | [ Term.EProj _; Term.EProj _; Term.EProj _ ] ->
            true
        | _ -> false
      in
      match (read left, read right) with
      | Term.VRigid (x, xs), Term.VRigid (y, ys)
        when x <> y && projected xs && projected ys ->
          let a, b =
            if List.length xs > List.length ys then (x, y) else (y, x)
          in
          if available a then a else if available b then b else variable
      | _ -> variable)
  | Term.VDef (id, Term.EApp _ :: Term.EApp left :: _) when id >= 0 -> (
      (* A relation can determine the first field while leaving the
         second as a projection. Give both fields their own slots if a
         subsequent row explicitly decomposes this pair. *)
      match Session.datatype_of e id with
      | Some { Term.indices; defined = true; _ } when indices >= 2 -> (
          match Eval.force e.core (Eval.force_operand e.core left) with
          | Term.VRigid (x, [ Term.EProj (0, _) ])
            when x < variable
                 && Clauses_refinement.available_pair e p variable x
                 && List.exists
                      (fun (row : Session.row) ->
                        Term.tick e.core;
                        List.exists
                          (function
                            | Session.P_con _, slot -> slot = x | _ -> false)
                          row.active)
                      p.rows ->
              x
          | _ -> variable)
      | _ -> variable)
  | _ -> variable
