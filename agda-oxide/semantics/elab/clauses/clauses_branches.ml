module Literal_cases = Clauses_refinement.Literal_cases

let require_literal_type, erased_match_cases =
  Clauses_refinement.(require_literal_type, erased_match_cases)

exception Undecided_split = Clauses_proof_elimination.Undecided_split

let mark_inexact, erased_split, aliases, refresh_target =
  Clauses_proof_elimination.(mark_inexact, erased_split, aliases, refresh_target)

module Split = Clauses_proof_elimination

type compiler =
  ?before_index:bool -> Session.state -> Session.problem -> Term.tree

let split_literal ~(compile : compiler) e (p : Session.problem) variable token =
  let module Cases = Literal_cases in
  (* Agda does not track the literals that a dot pattern excludes, so its
     exactness and reachability differ from this case tree there. *)
  if List.exists (fun (row : Session.row) -> row.dots <> []) p.rows then (
    Session.undecided e token CoverageNoExactSplit;
    Session.undecided e token UnreachableClauses);
  if variable < p.flexible then
    Session.fail e token
      "cannot match on a variable that is bound outside this definition";
  if
    (Context.slot_binder p.ctx variable).Term.irrelevant
    && e.Session.erasing = 0
  then Session.fail e token "cannot match on an irrelevant argument";
  if
    (Context.slot_binder p.ctx variable).Term.erased && e.compile_time = 0
    && not (erased_split e p variable)
  then Session.unsupported e token "a match on an erased argument";
  let owns = aliases e p variable in
  let rec key = function
    | [] -> None
    | (Session.P_literal (literal, token), slot) :: rest ->
        Term.tick e.core;
        if owns slot then (
          require_literal_type e p.ctx slot literal token;
          Some literal)
        else key rest
    | _ :: rest ->
        Term.tick e.core;
        key rest
  in
  let cases = ref (Cases.of_list []) and fallback = ref [] in
  List.iteri
    (fun index (row : Session.row) ->
      Term.tick e.core;
      let entry = (index, row) in
      match key row.active with
      | None -> fallback := entry :: !fallback
      | Some literal ->
          cases :=
            Cases.update literal
              (function
                | None -> Some [ entry ] | Some rows -> Some (entry :: rows))
              !cases)
    p.rows;
  let fallback = List.rev !fallback in
  let order (left, _) (right, _) =
    Term.tick e.core;
    Int.compare left right
  in
  let branch (literal, rows) =
    Term.tick e.core;
    let rows = List.map snd (List.merge order (List.rev rows) fallback) in
    let rows = mark_inexact e p.ctx variable rows in
    let ctx =
      Session.refine e p.ctx ~flexible:p.flexible variable (Term.VLit literal)
    in
    let target = refresh_target e ctx p.target in
    (literal, compile e { p with Session.ctx; Session.rows; Session.target })
  in
  let cases = Iarray.of_list (List.map branch (Cases.bindings !cases)) in
  let fallback = compile e { p with Session.rows = List.map snd fallback } in
  Term.Split_literal { slot = variable; cases; fallback }

let rec introduce ~(compile : compiler) ?(before_index = false) e
    (p : Session.problem) (first : Session.row) =
  let target =
    match Eval.force e.Session.core p.target with
    | Term.VFlex _ as target when first.Session.trailing = Session.Let_binding
      -> (
        (* Let arguments are lambda binders. As for a checked lambda,
           the next unnamed argument can determine a missing Pi. *)
        match first.rest with
        | {
            Session.argument = None;
            Session.pattern = (Session.P_var _ | Session.P_wild) as pattern;
            Session.visibility;
            Session.origin;
          }
          :: _ ->
            let name =
              match pattern with Session.P_var (name, _) -> name | _ -> "_"
            in
            let binder = { (Term.explicit name) with Term.visibility } in
            Option.value
              (Metas.refine_to_function e p.ctx origin binder target)
              ~default:target
        | _ -> target)
    | target -> target
  in
  match target with
  | Term.VBlocked (_, _, blocker)
    when blocker >= 0 && Instances.resolve_blocker e blocker ->
      (* An instance can compute the next binder of a pattern lambda.
         The expected result may determine the selected instance's fresh
         parameters. Replay its equations before inspecting the pattern. *)
      Term.tick e.core;
      if Term.postponed e.core <> [] then Metas.retry_equations e;
      introduce ~compile e p first
  | Term.VPi (binder, domain, closure) ->
      let slot = p.ctx.level in
      let ctx =
        Clauses_refinement.bind_argument e.core p first binder domain closure
      in
      let target = Eval.instantiate e.core closure (Term.VRigid (slot, [])) in
      let rows =
        List.map
          (fun row ->
            match row.Session.rest with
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
                        Session.Forward
                          { first_slot = slot; expected = p.target };
                    }
                | Session.Forward _ -> row)
            | pattern :: _ ->
                Session.fail e pattern.Session.origin
                  "unexpected hidden argument pattern")
          p.rows
      in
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
  | other -> (
      let token =
        match first.rest with
        | pattern :: _ -> pattern.Session.origin
        | [] -> first.rhs.node.token
      in
      match Session.path_type e other with
      | Some (_, family, x, y) -> path_slot ~compile e p token family x y
      | None -> (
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
               ^ Session.show e p.ctx other)))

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

let split ~(compile : compiler) ?source (e : Session.state)
    (p : Session.problem) (row : Session.row) variable absurd token =
  if absurd then absurd_clause e p row token;
  (* An index equation can identify a fresh field with a captured
     variable. The pattern belongs to that field. Keep the captured
     slot as the discriminant and refresh its dependents below. *)
  (if variable < p.flexible then
     let local_field =
       match source with
       | Some slot when slot >= p.flexible && aliases e p variable slot ->
           let binder = Context.slot_binder p.ctx slot in
           not (binder.Term.irrelevant || binder.erased)
       | _ -> false
     in
     if not local_field then
       Session.fail e token
         "cannot match on a variable that is bound outside this definition");
  if e.instance_obligations <> [] then
    Split.resolve_split_domain e (Context.slot_type p.ctx variable);
  if
    e.defer_local_types
    && Option.is_none e.postponed_definitions
    && Term.postponed e.core <> []
  then Split.retry_projected_domain e (Context.slot_type p.ctx variable);
  (* Under an irrelevant field nothing is used relevantly, so an irrelevant
     argument may be matched there as any other. A proof follows the rule
     for Prop below instead. *)
  if
    (Context.slot_binder p.ctx variable).Term.irrelevant && (not absurd)
    && e.erasing = 0
    && not (Session.proposition e p.ctx (Context.slot_type p.ctx variable))
  then Session.fail e token "cannot match on an irrelevant argument";
  let erased_scrutinee =
    (Context.slot_binder p.ctx variable).Term.erased && (not absurd)
    && e.compile_time = 0
    && not (erased_split e p variable)
  in
  match
    match Indices.constructor_cases e p variable with
    | None when not (absurd || erased_scrutinee) ->
        Indices.recursive_path_cases e p variable token
    | result -> result
  with
  | None
    when absurd && Indices.is_one_empty e (Context.slot_type p.ctx variable) ->
      other_absurd_patterns ~compile e p row token;
      Term.Unreachable
  | None -> (
      let message =
        "cannot match on a value of type "
        ^ Session.show e p.ctx (Context.slot_type p.ctx variable)
        ^ ": it is not a defined datatype"
      in
      (* A type that a stuck call computes, such as [Levels n], may become
         a datatype once another split refines [n]. *)
      match Eval.force e.core (Context.slot_type p.ctx variable) with
      | Term.VDef (data, _) when Session.Ids.mem e.session.higher_inductive data
        ->
          Session.unsupported e token
            "pattern matching on higher inductive types"
      | Term.VBlocked _ | Term.VFlex _ ->
          raise (Undecided_split (token, message))
      | _ -> Session.fail e token message)
  | Some (data, _) when (Term.global e.core data).Term.sealed ->
      Session.fail e token
        ("cannot split on abstract data type "
        ^ Term.short_name (Term.global e.core data).Term.name)
  | Some (data, _) when Session.Ids.mem e.session.coinductive data ->
      Session.fail e token
        "pattern matching on coinductive types is not allowed"
  | Some (data, _)
    when (not absurd)
         && (match Session.datatype_of e data with
            | Some { Term.record = true; _ } ->
                Session.Ids.mem e.session.inductive_records data
            | _ -> true)
         && Split.proposition_datatype e data
         && not (Session.proposition e p.ctx p.target) ->
      (* As upstream: a proof can only decide another proof. Matching on
         its constructors for a value in Set would tell apart proofs that
         are all equal. An absurd pattern leaves no case to tell apart,
         and a record in Prop has only proofs to give, unless it is
         inductive. *)
      Session.fail e token
        "cannot split on a datatype in Prop unless the target is in Prop"
  | Some (data, _)
    when (not absurd) && Session.Ids.mem e.session.unmatchable data ->
      Session.fail e token
        ("cannot match on the record "
        ^ Term.short_name (Term.global e.core data).Term.name
        ^ ": it has no eta-equality and no pattern directive")
  | Some (data, cases) ->
      if not absurd then Split.check_fibrant_split e p variable data token;
      let name constructor =
        Term.short_name (Term.global e.core constructor).Term.name
      in
      (* When checking one clause before coverage, an unrelated constructor
         need not match the still-general indices. The complete case tree
         must still decide every branch, including these siblings. *)
      let unrelated constructor =
        match (e.clause_mode, source, p.rows) with
        | Session.Own_context (owner, _), Some slot, [ only ]
          when owner = p.owner && slot = variable && only == row
               && (not (absurd || erased_scrutinee))
               && not (Session.Ids.mem e.session.higher_inductive data) ->
            List.exists
              (function
                | Session.P_con (ids, _, at), target
                  when target = slot && at = token ->
                    not (List.mem constructor ids)
                | _ -> false)
              row.active
        | _ -> false
      in
      (* Decide every required constructor before compiling a branch. *)
      Array.iter
        (fun ((constructor, _, outcome) as case) ->
          match outcome with
          | Indices.Undecided _ when unrelated constructor -> ()
          | Indices.Undecided reason ->
              raise
                (Undecided_split
                   ( token,
                     Printf.sprintf
                       "cannot decide whether the constructor %s applies: %s"
                       (name constructor) reason ))
          | Indices.Refined _
            when absurd && not (Indices.excluded e p data case) ->
              raise
                (Undecided_split
                   ( token,
                     Printf.sprintf
                       "this pattern is not absurd: the constructor %s applies"
                       (name constructor) ))
          | Indices.Refined _ | Indices.Excluded -> ())
        cases;
      if erased_scrutinee then erased_match_cases e p variable token data cases;
      let indexed =
        match Session.datatype_of e data with
        | Some { Term.indices; _ } -> indices > 0 && not absurd
        | None -> false
      in
      if indexed then Split.check_prop_transport e p row variable data cases;
      let index_shapes = ref None in
      let remember ordinal (ctx : Session.ctx) =
        match
          Split.index_refinements e p.ctx (ctx.level - 1 - variable) ctx
        with
        | [] -> ()
        | facts ->
            let shapes =
              match !index_shapes with
              | Some shapes -> shapes
              | None ->
                  let shapes = Array.make (Array.length cases) [] in
                  index_shapes := Some shapes;
                  shapes
            in
            shapes.(ordinal) <- facts
      in
      let points =
        if Session.Ids.mem e.session.higher_inductive data then
          Array.make (Array.length cases) None
        else [||]
      in
      let branches =
        Iarray.init (Array.length cases) (fun ordinal ->
            let _, fields, outcome = cases.(ordinal) in
            match outcome with
            | Indices.Excluded | Indices.Undecided _ -> None
            | Indices.Refined _ when absurd -> None
            | Indices.Refined (ctx, value) ->
                if indexed then remember ordinal ctx;
                (* What a match on an erased argument binds is erased too. *)
                let ctx =
                  if erased_scrutinee then Context.erase_from p.ctx.level ctx
                  else ctx
                in
                let ctx =
                  (* A first direct split without index equations opens
                     the fields from parameters predating the argument.
                     No type in that telescope can mention the new slot. *)
                  let fresh =
                    (not indexed) && fields > 0 && variable = p.flexible
                    && Indices.direct_argument p variable
                  in
                  Context.refine e.core ctx ~fresh
                    ~flexible:(min p.flexible variable) variable value
                in
                let target = refresh_target e ctx p.target in
                if indexed then
                  Split.check_indexed_motive e row token p.ctx p.target ctx
                    target;
                (* Agda splits a record with eta lazily. *)
                let rows =
                  match Session.datatype_of e data with
                  | Some { Term.record = true; Term.eta = true; _ } -> p.rows
                  | _ -> mark_inexact e p.ctx variable p.rows
                in
                let boundaries =
                  let recursive slot =
                    Split.recursive_boundary e p ctx fields slot (fun env ->
                        Eval.apply_global e.core p.owner
                          (Split.owner_arguments e p env))
                  in
                  let call env =
                    Split.boundary_call e p token data points variable env
                  in
                  match Eval.path_constructor e.core value with
                  | Some (id, _, Eval.Higher_faces coordinates) ->
                      let boundary =
                        if (Session.constructor_of e id).Term.fields = 0 then
                          fun slot ->
                          Split.recursive_boundary e p ctx fields slot call
                        else recursive
                      in
                      List.fold_left
                        (fun boundaries -> function
                          | { Term.operand_raw = Term.VRigid (slot, []) } ->
                              boundary slot :: boundaries
                          | _ ->
                              raise
                                (Term.Internal
                                   "path split without a fresh interval"))
                        p.boundaries
                        (List.rev (Eval.observed_fields e.core coordinates))
                  | Some
                      ( _,
                        _,
                        Eval.Square_faces
                          (Term.VRigid (i, []), Term.VRigid (j, [])) ) ->
                      Split.recursive_boundary e p ctx fields i call
                      :: Split.recursive_boundary e p ctx fields j call
                      :: p.boundaries
                  | Some
                      ( _,
                        _,
                        Eval.Line_faces
                          (Term.VRigid (slot, []), Term.VCon _, Term.VCon _) )
                    when not (Indices.direct_argument p variable) ->
                      Split.recursive_boundary e p ctx fields slot call
                      :: p.boundaries
                  | Some (_, _, Eval.Line_faces (Term.VRigid (slot, []), _, _))
                    when not (Indices.direct_argument p variable) ->
                      recursive slot :: p.boundaries
                  | Some (_, _, Eval.Line_faces (Term.VRigid (slot, []), x, y))
                    ->
                      let endpoint point =
                        call ({ Term.operand_raw = point } :: List.tl p.ctx.env)
                      in
                      Split.path_boundary slot (endpoint x) (endpoint y)
                      :: p.boundaries
                  | Some _ ->
                      raise
                        (Term.Internal "path split without a fresh interval")
                  | None -> p.boundaries
                in
                let branch =
                  let problem =
                    {
                      p with
                      Session.ctx;
                      Session.target;
                      Session.rows;
                      Session.boundaries;
                    }
                  in
                  if
                    boundaries != p.boundaries && (not indexed)
                    && Indices.direct_argument p variable
                    && p.ctx.level = p.flexible + List.length p.exposed
                  then (
                    let previous = e.point_split in
                    e.point_split <-
                      Some
                        {
                          Session.owner_id = p.owner;
                          Session.data_id = data;
                          Session.arity = p.ctx.level;
                          Session.points;
                        };
                    Fun.protect
                      ~finally:(fun () -> e.point_split <- previous)
                      (fun () -> Some (fields, compile e problem)))
                  else Some (fields, compile e problem)
                in
                if Array.length points > 0 then points.(ordinal) <- branch;
                branch)
      in
      if absurd then other_absurd_patterns ~compile e p row token;
      Term.Split
        {
          slot = variable;
          data;
          branches;
          index_refinements = Option.map Iarray.of_array !index_shapes;
        }
