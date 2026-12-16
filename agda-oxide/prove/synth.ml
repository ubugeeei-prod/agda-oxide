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
let trial st run = ignore (Unify.trial ~commit:false st.env.core run)

let cost_lambda, cost_absurd, cost_hidden_meta, cost_new_meta =
  Components.(cost_lambda, cost_absurd, cost_hidden_meta, cost_new_meta)

(* [solve st ctx goal budget k] calls [k expr term remaining] for each
   expression of type [goal] in [ctx] whose cost fits [budget]. *)
let rec solve st (ctx : Context.t) goal budget k =
  spend st;
  match force st goal with
  | Term.VPi (binder, domain, closure) as goal when budget >= cost_lambda ->
      (* A local of the very function type, which the lambda below would
         only expand. *)
      List.iter
        (fun (head : Components.head) ->
          if head.cost <= budget then
            try
              trial st (fun () ->
                  spend st;
                  Unify.equate_types st.env.core
                    ~variable_type:(stack_ fun slot ->
                      Context.slot_type ctx slot)
                    ctx.Context.level head.type_ goal;
                  match head.render [] with
                  | Some expr -> k expr head.term (budget - head.cost)
                  | None -> ())
            with Term.Internal _ | Term.Invalid_function_sort -> ())
        (Components.function_locals st.env ctx);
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
      List.iter
        (fun (head : Components.head) ->
          if head.cost <= budget then attempt st ctx goal budget k head)
        (Components.type_locals st.env ctx)
  | goal ->
      List.iter
        (fun (head : Components.head) ->
          if head.cost <= budget then attempt st ctx goal budget k head)
        (Components.heads st.env ctx goal)

(* Visible arguments in source order, except that type arguments come
   last: the other arguments usually determine them by unification. *)
and order st subgoals =
  let types, others =
    List.partition
      (fun (_, _, domain) ->
        match force st domain with Term.VSort _ -> true | _ -> false)
      (List.rev subgoals)
  in
  others @ types

(* Whether a call passes a smaller variable as one of its arguments, hidden
   ones included, after unification solved them. *)
and decreasing st ctx term =
  match term with
  | Term.App (head, argument) ->
      (match force st (Context.eval st.env.core ctx argument) with
      | Term.VRigid (level, []) -> List.mem level st.env.smaller
      | _ -> false)
      || decreasing st ctx head
  | _ -> false

(* Apply a component to fresh metavariables, then each projection of its
   path, unify the result with the goal, and solve the visible arguments
   from left to right. *)
and attempt st ctx goal budget k (head : Components.head) =
  spend st;
  let core = st.env.core in
  try
    trial st (fun () ->
        (* The arguments up to the result, the visible ones last first, and
           how many of them are visible. *)
        let rec spine term type_ cost subgoals visible count =
          match force st type_ with
          | Term.VPi (binder, domain, closure) when count < 64 ->
              let meta = Context.fresh_meta core ctx in
              let value = Context.eval core ctx meta in
              let explicit = binder.Term.visibility = Term.Explicit in
              spine
                (Term.App (term, meta))
                (instantiate st closure value)
                (if explicit then cost else cost + cost_hidden_meta)
                (if explicit then
                   (List.length subgoals, value, domain) :: subgoals
                 else subgoals)
                (if explicit then visible + 1 else visible)
                (count + 1)
          | result -> (term, result, cost, subgoals, visible)
        in
        let term, result, cost, subgoals, visible =
          spine head.term head.type_ head.cost [] 0 0
        in
        let term, result, cost, subgoals, groups =
          List.fold_left
            (fun (term, result, cost, subgoals, groups)
                 (projection : Components.global) ->
              let term, type_ =
                Components.project st.env ctx term result projection
              in
              let term, result, cost, subgoals, visible =
                spine term type_ cost subgoals 0 0
              in
              ( term,
                result,
                cost,
                subgoals,
                (projection.name, visible) :: groups ))
            (term, result, cost, subgoals, [])
            head.path
        in
        let render =
          Components.render_path head.render visible (List.rev groups)
        in
        let count = List.length subgoals in
        (* Render the arguments in source order: the component's own, then
           those its solved result type took. *)
        let complete term done_ budget =
          let in_order =
            List.map snd
              (List.stable_sort
                 (fun (left, _) (right, _) -> Int.compare left right)
                 done_)
          in
          let own = List.filteri (fun index _ -> index < count) in_order
          and later = List.filteri (fun index _ -> index >= count) in_order in
          match render own with
          | Some expr when (not head.recursive) || decreasing st ctx term ->
              k
                (if later = [] then expr else Expr.Apply (expr, later))
                term budget
          | Some _ | None -> ()
        in
        let unify result =
          Unify.equate_types core
            ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
            ctx.Context.level result goal [@nontail]
        in
        (* A visible argument's cost is charged when it is solved. *)
        if cost <= budget then
          if Components.stuck st.env result then
            (* A result such as [∥ a ∥] that computes only once the
               arguments are known, perhaps to a function type: solve them
               first, then apply the term to what the type now takes. *)
            arguments_of st ctx (order st subgoals) [] (budget - cost)
              (fun done_ budget ->
                let term, result, _, more, _ = spine term result 0 [] 0 0 in
                unify result;
                arguments_of st ctx
                  (order st
                     (List.map
                        (fun (index, value, domain) ->
                          (index + count, value, domain))
                        more))
                  done_ budget (complete term))
          else (
            unify result;
            arguments_of st ctx (order st subgoals) [] (budget - cost)
              (complete term)))
  with Term.Internal _ | Term.Invalid_function_sort -> ()

(* Solve the visible arguments in turn, then [finish] with each solution
   (by source position) and the remaining budget. *)
and arguments_of st ctx subgoals done_ budget finish =
  match subgoals with
  | [] -> finish done_ budget
  | (index, value, domain) :: rest -> (
      let solved =
        match force st value with
        | Term.VFlex _ -> None
        | solved ->
            Components.of_term st.env ctx.Context.names
              (Eval.quote st.env.core ctx.level solved)
      in
      match solved with
      | Some argument ->
          arguments_of st ctx rest ((index, argument) :: done_) budget finish
      | None ->
          if budget >= cost_new_meta then
            solve st ctx domain (budget - cost_new_meta)
              (fun argument argument_term remaining ->
                try
                  trial st (fun () ->
                      Unify.equate st.env.core ctx.level value
                        (Context.eval st.env.core ctx argument_term);
                      arguments_of st ctx rest
                        ((index, argument) :: done_)
                        remaining finish)
                with Term.Internal _ | Term.Invalid_function_sort -> ()))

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

let compare_candidates (left : candidate) (right : candidate) =
  match (left.settled, right.settled) with
  | true, false -> -1
  | false, true -> 1
  | _ -> (
      match Int.compare left.cost right.cost with
      | 0 -> (
          match Int.compare (Expr.size left.expr) (Expr.size right.expr) with
          | 0 -> String.compare left.text right.text
          | order -> order)
      | order -> order)

let search ?(limits = default_limits) ?(interrupt = fun () -> false)
    ?(recursive = []) ?(smaller = []) ?(hints = []) (goal : Elab.goal) =
  if
    limits.max_cost < 0 || limits.max_candidates < 0 || limits.max_steps < 0
    || limits.max_heads < 0
  then invalid_arg "Synth.search: negative limit";
  let core = goal.Session.goal_core in
  let names, taken = Synth_scope.index_scope goal.goal_scope in
  let rec st =
    {
      env =
        {
          Components.core;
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
  let postponed = core.Term.postponed in
  let exhausted =
    if limits.max_candidates = 0 then false
    else
      try
        let rec deepen limit =
          solve st goal.goal_ctx goal.goal_type limit (fun expr _ remaining ->
              (* Retry the equations the candidate postponed: one that is
                 now false refutes it, and one that still waits ranks it
                 after every candidate whose equations were all solved. *)
              match Unify.wake core with
              | () ->
                  record st limit expr remaining
                    ~settled:(core.Term.postponed == postponed)
              | exception
                  (Term.Mismatch | Term.Internal _ | Term.Invalid_function_sort)
                ->
                  ());
          if limit < limits.max_cost then
            deepen (min limits.max_cost (limit + 10))
        in
        deepen (min limits.max_cost 10);
        false
      with
      | Enough -> false
      | Out_of_steps | Term.Resource_exhausted _ -> true
  in
  {
    candidates = List.sort compare_candidates st.candidates;
    steps = limits.max_steps - st.steps;
    exhausted;
  }
