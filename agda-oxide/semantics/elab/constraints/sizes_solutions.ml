(* Solving ([Agda.TypeChecking.SizedTypes.Solve]). *)

module Clusters = Sizes_clusters

let active, is_builtin, size_type, solver_expression =
  Sizes_views.(active, is_builtin, size_type, solver_expression)

(* A size inferred in the type of a generalizable variable can be an
   endpoint of a pending comparison. It must stay writable for the size
   solver, even when its owner becomes a parameter of the signature. *)
let constrained e meta =
  let mentions value =
    List.exists
      (function Sizes_views.Meta_size (id, _, _) -> id = meta | _ -> false)
      (Sizes_views.max_view e value)
  in
  List.exists
    (fun c -> mentions c.Session.size_left || mentions c.size_right)
    !(e.Session.size_constraints)

(* [getSizeHypotheses]: [j < u] for every [j : Size< u] of the context. *)
let hypotheses e ctx =
  List.concat
    (List.init ctx.Context.level (fun level ->
         match Sizes_comparison.bound e ctx level with
         | Some above -> (
             match solver_expression e above with
             | Some (right, None) ->
                 [
                   ({ left = Rigid (level, 0); cmp = Lt; right }
                     : Size_solver.constraint_);
                 ]
             | _ -> [])
         | None -> []))

let rec drop count list =
  if count <= 0 then list
  else match list with [] -> [] | _ :: rest -> drop (count - 1) rest

let cannot_solve e (c : Session.size_constraint) reason =
  Session.fail e c.size_token
    (Printf.sprintf "Cannot solve size constraints: %s =< %s%s"
       (Session.show e c.size_ctx c.size_left)
       (Session.show e c.size_ctx c.size_right)
       (if reason = "" then "" else " (" ^ reason ^ ")"))

let size_meta e (obligation : Session.obligation) =
  match Eval.force e.Session.core obligation.obligation_meta with
  | Term.VFlex (meta, spine)
    when Option.is_some (size_type e obligation.obligation_type) ->
      Some (meta, spine)
  | _ -> None

let compare_again ~assign e (c : Session.size_constraint) =
  try
    Sizes_comparison.compare_sizes e c.size_ctx c.size_token ~assign Leq
      c.size_left c.size_right
  with Term.Mismatch -> cannot_solve e c ""

(* Retry a comparison now that metavariables may be solved; it may wait
   again. *)
let retry e c = compare_again ~assign:true e c
let check_solved e c = compare_again ~assign:false e c

let size_builtin e name =
  match Session.builtin e name with
  | Some id -> Term.Def id
  | None -> raise (Term.Internal name)

(* The first argument that is the variable [level]. *)
let argument_position (e : Session.state) arguments level =
  let rec find index = function
    | [] -> None
    | Term.EApp value :: rest -> (
        match Eval.force e.core (Eval.force_operand e.core value) with
        | Term.VRigid (found, []) when found = level -> Some index
        | _ -> find (index + 1) rest)
    | Term.EProj _ :: rest -> find (index + 1) rest
  in
  find 0 arguments

let rec repeat count wrap term =
  if count <= 0 then term else repeat (count - 1) wrap (wrap term)

(* Give a size metavariable a solution of the solver: ∞, or a variable
   among its arguments plus successors ([assignMeta]). A variable it is not
   applied to makes the solution ∞, as upstream. The solution is installed
   directly: the arguments need not be distinct variables. *)
let assign (e : Session.state) (meta, spine) (expression : Size_solver.expr) =
  if not (Term.meta_solved e.core meta || Term.meta_frozen e.core meta) then
    let arguments = List.rev spine in
    let count = List.length arguments in
    let infinite = size_builtin e "SIZEINF" in
    let body =
      match expression with
      | Rigid (level, offset) -> (
          match argument_position e arguments level with
          | Some index ->
              repeat offset
                (fun term -> Term.App (size_builtin e "SIZESUC", term))
                (Term.Var (count - 1 - index))
          | None -> infinite)
      | _ -> infinite
    in
    let solution =
      repeat count (fun term -> Term.Lam (Term.explicit "x", term)) body
    in
    Unify.set_solution e.core meta (Eval.eval e.core [] solution)

(* At a top-level signature Agda defaults unconstrained sizes before
   checking clauses. Local definitions can still learn their sizes from
   the enclosing clause. Leave pending comparisons for the solver. *)
let default_signature e mark =
  if active e && e.Session.nesting = 0 && Term.postponed e.core = [] then
    List.iter
      (fun obligation ->
        match Eval.force e.core obligation.Session.obligation_meta with
        | Term.VFlex (meta, spine)
          when meta >= mark
               && size_type e obligation.obligation_type = Some None
               && List.for_all
                    (function Term.EApp _ -> true | Term.EProj _ -> false)
                    spine
               && not (constrained e meta) ->
            assign e (meta, spine) Infinity
        | _ -> ())
      e.obligations

(* The constraint in the solver's format, if it has one. *)
let cluster_member e (c : Session.size_constraint) : _ Clusters.member option =
  match (solver_expression e c.size_left, solver_expression e c.size_right) with
  | Some (left, l), Some (right, r) ->
      let solver = { Size_solver.left; cmp = Le; right } in
      if not (Size_solver.consistent solver) then
        cannot_solve e c "the constraint is contradictory";
      Some { source = c; solver; metas = List.filter_map Fun.id [ l; r ] }
  | _ -> None

let contradictory members reason e =
  let member : _ Clusters.member = List.hd members in
  cannot_solve e member.source reason

let longest_context
    (members : (Session.size_constraint, _) Clusters.member list) =
  List.fold_left
    (fun (best : Session.ctx) (member : _ Clusters.member) ->
      let ctx = member.source.Session.size_ctx in
      if ctx.level > best.level then ctx else best)
    (List.hd members).source.size_ctx members

(* Whether the member's comparison makes sense in the context [longest].
   Upstream casts each constraint to the longest context of its cluster and
   leaves out those it cannot cast; they are compared again afterwards. agx
   casts a context only into an extension of it. *)
let is_castable (longest : Session.ctx) (member : _ Clusters.member) =
  let ctx = member.source.Session.size_ctx in
  drop (longest.level - ctx.level) longest.types == ctx.types

let metas_of members =
  List.concat_map (fun (member : _ Clusters.member) -> member.metas) members

let solve_members e longest members =
  match
    Size_solver.solve ~hypotheses:(hypotheses e longest)
      (List.map (fun (member : _ Clusters.member) -> member.solver) members)
  with
  | Ok solution -> solution
  | Error reason -> contradictory members reason e
  | exception Size_solver.Resource_exhausted ->
      raise (Term.Resource_exhausted Term.Steps)

let install_solution e members spines (meta, expression) =
  match expression with
  | Size_solver.Infinity | Rigid _ ->
      assign e (meta, List.assoc meta spines) expression
  | Const _ | Flex _ -> contradictory members "no size solves it" e

let solve_cluster (e : Session.state) ~signature ~due ~default
    ({ ids; members } : _ Clusters.cluster) =
  let longest = longest_context members in
  let members, uncastable = List.partition (is_castable longest) members in
  let spines = metas_of members in
  List.iter
    (install_solution e members spines)
    (solve_members e longest members);
  (* A comparison between flexible sizes can leave both endpoints
     open. Default them together only if the whole cluster is due.
     A pending signature may still constrain an older endpoint. *)
  let default = default || List.for_all due ids in
  let default_meta ((id, _) as meta) =
    let in_signature =
      match signature with Some mark -> id >= mark | None -> false
    in
    if default || in_signature then assign e meta Size_solver.Infinity
  in
  List.iter default_meta spines;
  (* A meta from an uncastable comparison still has its original
     spine. It was absent from the solver, but can default to ∞
     there before the comparison is retried in its own context. *)
  List.iter default_meta (metas_of uncastable);
  let each check members =
    List.iter
      (fun (member : _ Clusters.member) -> check e member.source)
      members
  in
  if List.for_all (Term.meta_solved e.core) ids then each check_solved members
  else each retry members;
  each retry uncastable

(* [solveSizeConstraints]. With [default], metavariables that remain
   unsolved become ∞ ([DefaultToInfty]). Unconstrained size metavariables
   that are [due] become ∞ as well: agx requires the metavariables of a
   local definition to be solved when it is finished, where upstream
   leaves them to the enclosing declaration, which sets them to ∞.
   At a [signature] boundary, default only fresh unsolved endpoints in
   the constraint clusters. The ordinary signature pass handles the
   remaining unconstrained sizes. *)
let solve ?signature ?(due = fun _ -> false) (e : Session.state) ~default =
  if active e then (
    let constraints = List.rev !(e.size_constraints) in
    e.size_constraints := [];
    let members = List.map (fun c -> (c, cluster_member e c)) constraints in
    let clusters = Clusters.of_members (List.filter_map snd members) in
    List.iter (solve_cluster e ~signature ~due ~default) clusters;
    (* Constraints outside the solver's format are compared again. *)
    List.iter
      (fun (c, member) -> if Option.is_none member then retry e c)
      members;
    let is_constrained meta =
      List.exists
        (fun (cluster : _ Clusters.cluster) -> List.mem meta cluster.ids)
        clusters
    in
    List.iter
      (fun obligation ->
        match size_meta e obligation with
        | Some (meta, spine)
          when (default || due meta)
               && (not (is_constrained meta))
               && not (Term.meta_frozen e.core meta) ->
            assign e (meta, spine) Size_solver.Infinity
        | _ -> ())
      e.obligations)
