module Expr = Synth_expr
module Components = Synth_components

type limits = {
  max_cost : int;
  max_candidates : int;
  max_steps : int;
  max_heads : int;
}

let default_limits =
  { max_cost = 100; max_candidates = 8; max_steps = 100_000; max_heads = 256 }

type candidate = { expr : Expr.t; text : string; cost : int; settled : bool }
type outcome = { candidates : candidate list; steps : int; exhausted : bool }

exception Out_of_steps
exception Enough

type state = {
  env : Components.env;
  limits : limits;
  interrupt : unit -> bool;
  mutable steps : int;
  found : (string, unit) Hashtbl.t;
  mutable candidates : candidate list;
}

let spend st =
  if st.steps = 0 then raise Out_of_steps;
  st.steps <- st.steps - 1;
  if st.steps land 63 = 0 && st.interrupt () then raise Out_of_steps

let force st value = Eval.force st.env.core value
let instantiate st closure value = Eval.instantiate st.env.core closure value

(* Try [run] and roll the solutions back. An attempt whose terms turn out
   ill-formed finds nothing. *)
let trial st run =
  try ignore (Unify.trial ~commit:false st.env.core run)
  with Term.Internal _ | Term.Invalid_function_sort -> ()

let cost_lambda, cost_absurd, cost_hidden_meta, cost_new_meta =
  Components.(cost_lambda, cost_absurd, cost_hidden_meta, cost_new_meta)

(* A visible argument to solve: where the source writes it, and the
   metavariable that stands for it with its type. *)
type subgoal = { index : int; value : Term.value; domain : Term.value }

(* A component applied to fresh metavariables, with the type of the result
   and what the hidden arguments cost. *)
type application = {
  term : Term.term;
  type_ : Term.value;
  cost : int;
  subgoals : subgoal list;  (** The last argument first. *)
  visible : int;  (** Visible arguments since the last projection. *)
}

let apply_to term type_ = { term; type_; cost = 0; subgoals = []; visible = 0 }

(* Apply to a metavariable per argument that the type takes, at most 64. *)
let saturate st ctx application =
  let core = st.env.core in
  let rec apply application count =
    match force st application.type_ with
    | Term.VPi (binder, domain, closure) when count < 64 ->
        let meta = Context.fresh_meta core ctx in
        let value = Context.eval core ctx meta in
        let applied =
          {
            application with
            term = Term.App (application.term, meta);
            type_ = instantiate st closure value;
          }
        in
        let applied =
          if binder.Term.visibility = Term.Explicit then
            let index = List.length application.subgoals in
            {
              applied with
              subgoals = { index; value; domain } :: application.subgoals;
              visible = application.visible + 1;
            }
          else { applied with cost = application.cost + cost_hidden_meta }
        in
        apply applied (count + 1)
    | type_ -> { application with type_ }
  in
  apply application 0

(* Apply the projections of a path in turn. The result also has the name and
   the number of visible arguments of each. *)
let project st ctx application path =
  let step (application, groups) (projection : Components.global) =
    let term, type_ =
      Components.project st.env ctx application.term application.type_
        projection
    in
    let projected =
      saturate st ctx { application with term; type_; visible = 0 }
    in
    (projected, (projection.name, projected.visible) :: groups)
  in
  let projected, groups = List.fold_left step (application, []) path in
  (projected, List.rev groups)

let equate_types st (ctx : Context.t) type_ goal =
  Unify.equate_types st.env.core
    ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
    ctx.level type_ goal [@nontail]

(* Visible arguments in source order, except that type arguments come
   last: the other arguments usually determine them by unification. *)
let order st subgoals =
  let types, others =
    List.partition
      (fun { domain; _ } ->
        match force st domain with Term.VSort _ -> true | _ -> false)
      (List.rev subgoals)
  in
  others @ types

(* Whether a call passes a smaller variable as one of its arguments, hidden
   ones included, after unification solved them. *)
let rec decreasing st ctx term =
  match term with
  | Term.App (head, argument) ->
      (match force st (Context.eval st.env.core ctx argument) with
      | Term.VRigid (level, []) -> List.mem level st.env.smaller
      | _ -> false)
      || decreasing st ctx head
  | _ -> false

(* An argument that unification already determined, read back as source. *)
let known_argument st (ctx : Context.t) value =
  match force st value with
  | Term.VFlex _ -> None
  | known ->
      Components.of_term st.env ctx.names
        (Eval.quote st.env.core ctx.level known)

(* The solved arguments in source order: the first [count], which the
   component itself takes, and those its solved result type took. *)
let in_source_order solved ~count =
  let arguments =
    List.stable_sort (fun (left, _) (right, _) -> Int.compare left right) solved
    |> List.mapi (fun index (_, argument) -> (index, argument))
  in
  let own, later = List.partition (fun (index, _) -> index < count) arguments in
  (List.map snd own, List.map snd later)

(* [solve st ctx goal budget k] calls [k expr term remaining] for each
   expression of type [goal] in [ctx] whose cost fits [budget]. *)
let rec solve st (ctx : Context.t) goal budget k =
  spend st;
  match force st goal with
  | Term.VPi (binder, domain, closure) as goal when budget >= cost_lambda ->
      whole_locals st ctx goal budget k;
      let vis = Synth_scope.visibility binder.visibility in
      if Components.empty_datatype st.env domain && budget >= cost_absurd then
        k (Expr.Absurd_lambda vis)
          (Context.fresh_meta st.env.core ctx)
          (budget - cost_absurd);
      let name = Synth_scope.fresh st.env.taken ctx.names binder in
      let binder = { binder with Term.name } in
      let inner = Context.bind st.env.core ctx name binder domain in
      solve st inner
        (instantiate st closure (Term.VRigid (ctx.level, [])))
        (budget - cost_lambda)
        (fun body term remaining ->
          k (Expr.Lambda (vis, name, body)) (Term.Lam (binder, term)) remaining)
  | Term.VPi _ | Term.VFlex _ -> ()
  | Term.VSort _ as goal ->
      (* A type argument no other argument determined: a type variable. *)
      attempt_each st ctx goal budget k (Components.type_locals st.env ctx)
  | goal -> attempt_each st ctx goal budget k (Components.heads st.env ctx goal)

(* Locals of the very function type [goal], which a lambda would only
   expand. *)
and whole_locals st ctx goal budget k =
  List.iter
    (fun (head : Components.head) ->
      if head.cost <= budget then
        trial st (fun () ->
            spend st;
            equate_types st ctx head.type_ goal;
            match head.render [] with
            | Some expr -> k expr head.term (budget - head.cost)
            | None -> ()))
    (Components.function_locals st.env ctx)

and attempt_each st ctx goal budget k heads =
  List.iter
    (fun (head : Components.head) ->
      if head.cost <= budget then (
        spend st;
        trial st (fun () -> attempt st ctx goal budget k head)))
    heads

(* Apply a component to fresh metavariables, then each projection of its
   path, unify the result with the goal, and solve the visible arguments
   from left to right. *)
and attempt st ctx goal budget k (head : Components.head) =
  let own =
    saturate st ctx { (apply_to head.term head.type_) with cost = head.cost }
  in
  let applied, groups = project st ctx own head.path in
  let render = Components.render_path head.render own.visible groups in
  let count = List.length applied.subgoals in
  let finish term solved budget =
    let own, later = in_source_order solved ~count in
    match render own with
    | Some expr when (not head.recursive) || decreasing st ctx term ->
        k (if later = [] then expr else Expr.Apply (expr, later)) term budget
    | Some _ | None -> ()
  in
  (* A visible argument's cost is charged when it is solved. *)
  let budget = budget - applied.cost in
  if budget >= 0 then
    if Components.stuck st.env applied.type_ then
      (* A result such as [∥ a ∥] that computes only once the arguments are
         known, perhaps to a function type: solve them first, then apply the
         term to what the type now takes. *)
      arguments_of st ctx (order st applied.subgoals) [] budget
        (fun solved budget ->
          let extended =
            saturate st ctx (apply_to applied.term applied.type_)
          in
          equate_types st ctx extended.type_ goal;
          let more =
            List.map
              (fun subgoal -> { subgoal with index = subgoal.index + count })
              extended.subgoals
          in
          arguments_of st ctx (order st more) solved budget
            (finish extended.term))
    else (
      equate_types st ctx applied.type_ goal;
      arguments_of st ctx
        (order st applied.subgoals)
        [] budget (finish applied.term))

(* Solve the visible arguments in turn, then [finish] with each solution
   (by source position) and the remaining budget. *)
and arguments_of st ctx subgoals solved budget finish =
  match subgoals with
  | [] -> finish solved budget
  | { index; value; domain } :: rest -> (
      let continue argument remaining =
        let solved = (index, argument) :: solved in
        arguments_of st ctx rest solved remaining finish
      in
      match known_argument st ctx value with
      | Some argument -> continue argument budget
      | None ->
          if budget >= cost_new_meta then
            solve st ctx domain (budget - cost_new_meta)
              (fun argument term remaining ->
                trial st (fun () ->
                    Unify.equate st.env.core ctx.level value
                      (Context.eval st.env.core ctx term);
                    continue argument remaining)))

let record st limit expr remaining ~settled =
  let expr = Expr.eta expr in
  match Expr.render expr with
  | exception Expr.Too_long -> ()
  | text ->
      if not (Hashtbl.mem st.found text) then (
        Hashtbl.replace st.found text ();
        st.candidates <-
          { expr; text; cost = limit - remaining; settled } :: st.candidates;
        if List.length st.candidates >= st.limits.max_candidates then
          raise Enough)

(* Settled candidates first, then by cost, size and text. *)
let compare_candidates left right =
  let rank { settled; cost; expr; text } =
    (not settled, cost, Expr.size expr, text)
  in
  compare (rank left) (rank right)

(* Deepen the cost bound by ten until the largest is searched. *)
let deepen st (goal : Elab.goal) =
  let core = goal.Session.goal_core in
  let postponed = core.Term.postponed in
  (* Retry the equations the candidate postponed: one that is now false
     refutes it, and one that still waits ranks it after every candidate
     whose equations were all solved. *)
  let propose limit expr _ remaining =
    match Unify.wake core with
    | () ->
        record st limit expr remaining
          ~settled:(core.Term.postponed == postponed)
    | exception (Term.Mismatch | Term.Internal _ | Term.Invalid_function_sort)
      ->
        ()
  in
  let rec search limit =
    solve st goal.goal_ctx goal.goal_type limit (propose limit);
    if limit < st.limits.max_cost then
      search (min st.limits.max_cost (limit + 10))
  in
  search (min st.limits.max_cost 10)

let search ?(limits = default_limits) ?(interrupt = fun () -> false)
    ?(recursive = []) ?(smaller = []) ?(hints = []) (goal : Elab.goal) =
  if
    limits.max_cost < 0 || limits.max_candidates < 0 || limits.max_steps < 0
    || limits.max_heads < 0
  then invalid_arg "Synth.search: negative limit";
  let names, taken = Synth_scope.index_scope goal.goal_scope in
  let rec st =
    {
      env =
        {
          Components.core = goal.Session.goal_core;
          names;
          taken;
          recursive;
          smaller = [];
          hints;
          max_heads = limits.max_heads;
          spend = (fun () -> spend st);
          globals = None;
        };
      limits;
      interrupt;
      steps = limits.max_steps;
      found = Hashtbl.create 16;
      candidates = [];
    }
  in
  st.env.smaller <- Components.levels st.env goal.goal_ctx smaller;
  let exhausted =
    limits.max_candidates > 0
    &&
    match deepen st goal with
    | () | (exception Enough) -> false
    | exception (Out_of_steps | Term.Resource_exhausted _) -> true
  in
  {
    candidates = List.sort compare_candidates st.candidates;
    steps = limits.max_steps - st.steps;
    exhausted;
  }
