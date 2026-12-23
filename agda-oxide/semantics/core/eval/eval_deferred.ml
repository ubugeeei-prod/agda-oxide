module Levels = Eval_levels
module Operands = Eval_operands

(* A first projection can be an index in the type of the second
   field. A checked, fully applied proof can be expensive to normalize.
   Retain the application and all operands until the field is demanded. *)
let checked_pending (st : Term.t) id =
  st.call_inference = Term.Unique
  && st.retain_calls && st.faces.path < 0 && st.operand_capture = None
  && (not st.scope.reading_line)
  && (not st.scope.reading_endpoint)
  && (not (Operands.rewriting_active st))
  && id >= 0
  && id < st.scope.completed_globals
  &&
  let global = Term.global st id in
  global.projection_status = Term.Projection_candidate && not global.sealed

let first_field st id =
  match (Term.global st id).definition with
  | Term.Function
      {
        tree =
          Some
            (Term.Bind
              (Term.Bind
                (Term.Bind
                  (Term.Split
                    {
                      slot = 2;
                      branches = [: Some (2, tree) :];
                      index_refinements = None;
                      _;
                    }))));
        builtin = None;
        _;
      } -> (
      (* The split introduces both fields, followed by their aliases. *)
      match tree with
      | Term.Bound (Term.Var 1, Term.Bound (Term.Var 1, Term.Body (Term.Var 1)))
        ->
          not (Levels.returns_level st id)
      | _ -> false)
  | _ -> false

let plain_proof st id arity =
  match (Term.global st id).definition with
  | Term.Function { tree = Some (Term.Bind (Term.Body _)); builtin = None; _ }
    ->
      arity = 1 && not (Levels.returns_level st id)
  | Term.Function
      { tree = Some (Term.Bind (Term.Bind (Term.Body _))); builtin = None; _ }
    ->
      arity = 2 && not (Levels.returns_level st id)
  | _ -> false

(* A global's projection status can change at group completion. Recheck
   the spine and the original call shape when renaming pending results. *)
let pending_index st id spine (pending : Term.pending) =
  pending.callee = id && pending.arguments == spine && checked_pending st id
  &&
  match spine with
  | [ Term.EApp _ ] -> plain_proof st id 1
  | [ Term.EApp _; Term.EApp _ ] -> plain_proof st id 2
  | [ Term.EApp _; Term.EApp _; Term.EApp _ ] -> first_field st id
  | _ -> false

let checked_proof (engine : Operands.engine) st env first term =
  let plain id arity = checked_pending st id && plain_proof st id arity in
  if not (checked_pending st first && first_field st first) then Null
  else
    match term with
    | Term.App (Term.Def id, x) when plain id 1 ->
        Term.tick st;
        This (Operands.deferred_call id [ engine.eval st env x ])
    | Term.App (Term.App (Term.Def id, x), y) when plain id 2 ->
        Term.tick st;
        let b = engine.eval st env y in
        This (Operands.deferred_call id [ engine.eval st env x; b ])
    | _ -> Null

let checked_index (engine : Operands.engine) st env id x y proof =
  Term.tick st;
  let predicate = engine.eval st env y in
  let carrier = engine.eval st env x in
  Operands.deferred_call id [ carrier; predicate; proof ]

(* A dependent pair often carries a proof that the first projection
   never needs. Delay only a saturated application to local variables.
   Keep the original spine, including any metavariables it contains. *)
let second_field (engine : Operands.engine) st env ctor term =
  let eager () = engine.eval st env term in
  let rec plain n = function
    | Term.Bind rest when n > 0 -> plain (n - 1) rest
    | Term.Body _ -> n = 0
    | _ -> false
  in
  let rec collect count args = function
    | Term.App (fn, Term.Var i) when count < 12 ->
        collect (count + 1) (Operands.read_cell st env i :: args) fn
    | Term.Def id when id >= 0 && id < st.Term.scope.completed_globals -> (
        match Term.global st id with
        | {
         sealed = false;
         definition = Term.Function { tree = Some tree; builtin = None; _ };
         _;
        }
          when plain count tree && not (Levels.returns_level st id) ->
            Term.charge st count;
            Operands.deferred_call id args
        | _ -> eager ())
    | _ -> eager ()
  in
  if
    st.call_inference = Term.Lossy
    && st.retain_calls && st.operand_capture = None && st.faces.path < 0
    && (not
          (st.scope.reading_line || st.scope.reading_endpoint
          || Operands.rewriting_active st))
    && ctor >= 0
    && ctor < st.scope.completed_globals
    &&
    match (Term.global st ctor).definition with
    | Term.Constructor { fields = 2; datatype; _ } ->
        Term.eta_record st datatype
    | _ -> false
  then collect 0 [] term
  else eager ()

(* An argument of a demand call, evaluated at most once and only when its
   callee splits on it, reads it or gets stuck. A cell lives for one call:
   it is never stored in a value, the state or another domain. *)
type deferred = { operand : Term.term; mutable forced : Term.value or_null }
type argument_cell = Evaluated of Term.value | Deferred of deferred

(* The value standing for a cell that the selected leaf never reads.
   Unread pattern variables already hold it, as in [eval]'s path case. *)
let unread = Term.VDef (Term.erased, [])

(* Evaluating these operands costs no step and nothing a callee can skip.
   A definition is immediate unless it is a function without a constant. *)
let[@inline] immediate_operand st = function
  | Term.Var _ | Term.Con _ | Term.Lit _ | Term.Lam _ | Term.Meta _
  | Term.Sort _ ->
      true
  | Term.Def id when id < 0 || id >= st.Term.global_count -> false
  | Term.Def id -> (
      match st.Term.globals.(id).Term.definition with
      | Term.Function { Term.constant = None; _ } -> false
      | Term.Function _ | Term.Axiom | Term.Datatype _ | Term.Constructor _
      | Term.Primitive _ ->
          true)
  | Term.App _ | Term.Pi _ | Term.Proj _ -> false

(* Whether a discardable position of the spine, counted from
   [position] towards the head, holds an operand that costs work. *)
let rec demand_costly st discards position = function
  | Term.App (fn, operand) ->
      (discards land (1 lsl position) <> 0 && not (immediate_operand st operand))
      || demand_costly st discards (position - 1) fn
  | _ -> false

(* The evaluator state admits deferred operands. In the projection mode a
   demand call bypasses the projection cache for that call only; any other
   node falls back to [apply_definition], which consults the cache. *)
let[@inline] [@zero_alloc] demand_enabled st =
  match (st.Term.operand_capture, st.call_inference) with
  | None, Term.Unique -> not (Operands.rewriting_active st)
  | (None | Some _), (Term.Unique | Term.Marked _ | Term.Lossy) -> false

(* [extra] counts later operands that are already values. *)
let rec demand_spine st whole extra count = function
  | Term.App (fn, _) ->
      if count >= Sys.int_size - 2 then -1
      else demand_spine st whole extra (count + 1) fn
  | Term.Def id when id >= 0 && id < st.Term.global_count -> (
      let global = Array.unsafe_get st.globals id in
      match global.Term.call_plan with
      | Term.Demand_call plan -> (
          match global.definition with
          | Term.Function { Term.tree = Some tree; Term.builtin = None; _ }
            when tree == plan.Term.source
                 && count + extra >= plan.arity
                 && demand_costly st plan.discards (count - 1) whole ->
              id
          | _ -> -1)
      | _ -> -1)
  | _ -> -1

(* The head of an application whose callee may discard one of its
   operands, or [-1]. [term] holds the operands still to evaluate and
   [evaluated] the values of any later ones. The plan must still describe
   the installed tree, and some discardable position must hold an operand
   that costs work. Every other application keeps the ordinary evaluation
   order. *)
let[@zero_alloc] demand_head st term evaluated =
  if demand_enabled st then demand_spine st term (List.length evaluated) 0 term
  else -1

(* An operand that may cost work, judged without reading the store. *)
let[@inline] maybe_costly = function
  | Term.Var _ | Term.Con _ | Term.Lit _ | Term.Lam _ | Term.Meta _
  | Term.Sort _ ->
      false
  | Term.Def _ | Term.App _ | Term.Pi _ | Term.Proj _ -> true

(* In [s n (f n)], a local [s] can hold [λ n _ → n]. Its second operand is
   then never read, and computing it would repeat the recursion of [f].
   [fn] is the application before the operand. A bounded walk must prove
   that the body never reads the binding. *)
let discarded_call st env fn operand =
  let rec body_discards before body =
    match body with
    | Term.Lam (_, inner) when before > 0 -> body_discards (before - 1) inner
    | _ -> before = 0 && Eval_limits.term_slots 0 body land 1 = 0
  in
  let rec local before = function
    | Term.App (fn, _) when before < 16 -> local (before + 1) fn
    | Term.Var index -> (
        match Operands.read_cell st env index with
        | Term.VLam (_, closure) -> body_discards before closure.Term.body
        | _ -> false)
    | _ -> false
  in
  let rec call = function
    | Term.App (fn, _) -> call fn
    | Term.Def _ as head -> not (immediate_operand st head)
    | _ -> false
  in
  st.Term.operand_capture = None
  && (match st.call_inference with
     | Term.Unique | Term.Lossy -> true
     | Term.Marked _ -> false)
  && (not (Operands.rewriting_active st))
  && local 0 fn && call operand

(* In [step n (rec u A step base n)], a step can discard the recursive
   result through another function. Keep the complete call available for
   a later demand, even if the step returns a closure over the result. *)
let recursive_step (engine : Operands.engine) st env id body =
  match body with
  | Term.App
      ( Term.App (Term.Var step, Term.Var 0),
        Term.App
          ( Term.App
              ( Term.App (Term.App (Term.App (Term.Def self, u), a), Term.Var fn),
                Term.Var base ),
            Term.Var 0 ) )
    when self = id && step = fn && id >= 0
         && id < st.Term.scope.completed_globals
         && st.retain_calls && st.faces.path < 0 && demand_enabled st
         && (not (st.scope.reading_line || st.scope.reading_endpoint))
         &&
         match Term.global st id with
         | {
          sealed = false;
          call_plan = Term.Demand_call { arity = 5; source; _ };
          definition = Term.Function { tree = Some tree; builtin = None; _ };
          _;
         } ->
             tree == source && not (Levels.returns_level st id)
         | _ -> false -> (
      match (Operands.read_cell st env 0, Operands.read_cell st env fn) with
      | (Term.VLit (Term.Nat _) as n), (Term.VLam _ as step) ->
          Term.tick st;
          let base = Operands.read_cell st env base in
          let carrier = engine.eval st env a in
          let level = engine.eval st env u in
          let call =
            Operands.deferred_call id [ level; carrier; step; base; n ]
          in
          engine.apply_all st step [ n; call ]
      | _ -> engine.eval st env body)
  | _ -> engine.eval st env body

exception Demand_site

(* Whether some application in [tree] has a demand head. A walk past
   65,536 nodes answers yes, which only costs the search for heads. *)
let demand_sites_in st tree =
  let budget = ref 65_536 in
  let tick () =
    decr budget;
    if !budget < 0 then raise_notrace Demand_site
  in
  let rec term t =
    tick ();
    match t with
    | Term.App _ ->
        if demand_spine st t 0 0 t >= 0 then raise_notrace Demand_site;
        spine t
    | Term.Lam (binder, body) ->
        bound binder;
        term body
    | Term.Pi (binder, domain, body) ->
        bound binder;
        term domain;
        term body
    | Term.Proj (record, _, _) -> term record
    | Term.Sort
        (Term.Universe level | Term.Proposition level | Term.Strict level) ->
        term level
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        ()
  and spine = function
    | Term.App (fn, operand) ->
        tick ();
        term operand;
        spine fn
    | head -> term head
  and bound binder =
    Option.iter term binder.Term.tactic;
    match binder.transport_levels with
    | Term.Open_levels (domain, codomain) ->
        term domain;
        term codomain
    | Term.Unknown_levels | Term.Closed_levels _ -> ()
  and leaves = function
    | Term.Body body -> term body
    | Term.Bind rest -> leaves rest
    | Term.Bound (bound, rest) ->
        term bound;
        leaves rest
    | Term.Split { branches; _ } ->
        Iarray.iter (Option.iter (fun (_, subtree) -> leaves subtree)) branches
    | Term.Split_literal { cases; fallback; _ } ->
        Iarray.iter (fun (_, subtree) -> leaves subtree) cases;
        leaves fallback
    | Term.Unreachable | Term.Copattern _ -> ()
  in
  match leaves tree with () -> false | exception Demand_site -> true

let[@inline never] find_demand_sites st global =
  match global.Term.definition with
  | Term.Function { Term.tree = Some tree; _ } ->
      let present = demand_sites_in st tree in
      global.demand_sites <-
        (if present then Term.Sites_present else Term.Sites_absent);
      present
  | _ -> false

(* Whether running a leaf of [id] should look for demand heads. The answer
   is found once per function and only affects evaluation speed. *)
let[@inline] demand_leaf st id =
  id >= 0 && id < st.Term.global_count
  &&
  let global = Array.unsafe_get st.globals id in
  match global.Term.demand_sites with
  | Term.Sites_absent -> false
  | Term.Sites_present -> true
  | Term.Sites_unknown -> find_demand_sites st global

(* Inside a leaf with demand sites, look for a demand head before
   evaluating an operand that may cost work. *)
let[@inline never] rec demand_operand (engine : Operands.engine) st env tail
    next head fn argument first rest =
  let evaluated = first :: rest in
  let id = demand_head st head evaluated in
  if id >= 0 then demand_call engine st env id head evaluated
  else
    let argument = engine.eval st env argument in
    engine.eval_application_from st env tail next fn argument evaluated

(* A call whose callee may discard an operand. Walk the demand evidence of
   its tree with deferred operands, at the caller's depth like the ordinary
   order that evaluates them first. A leaf evaluates exactly the cells it
   reads, then charges the depth and step of [run]. Any other node
   evaluates every remaining operand and makes the ordinary call, which
   pays no step twice because a split charges none. *)
and demand_call (engine : Operands.engine) st env id term evaluated =
  let rec collect cells = function
    | Term.App (fn, operand) ->
        let cell =
          match operand with
          | Term.Var index -> Evaluated (Operands.read_cell st env index)
          | operand when immediate_operand st operand ->
              Evaluated (engine.eval st env operand)
          | operand -> Deferred { operand; forced = Null }
        in
        collect (cell :: cells) fn
    | _ -> cells
  in
  let all = collect (List.map (fun value -> Evaluated value) evaluated) term in
  match st.Term.globals.(id).Term.call_plan with
  | Term.Demand_call plan ->
      demand_run engine st env id all plan.Term.demand [] 0 all
  | _ -> raise (Term.Internal "demand call without a plan")

and demand_run (engine : Operands.engine) st env id all demand cells size
    remaining =
  match demand with
  | Term.Demand_bind rest -> (
      match remaining with
      | cell :: more ->
          demand_run engine st env id all rest (cell :: cells) (size + 1) more
      | [] -> demand_fallback engine st env id all)
  | Term.Demand_alias { index; rest } ->
      demand_run engine st env id all rest
        (Term.lookup cells index :: cells)
        (size + 1) remaining
  | Term.Demand_split { slot; branches } -> (
      let input =
        demand_force engine st env (Term.lookup cells (size - 1 - slot))
      in
      match engine.force st input with
      | Term.VCon (constructor, fields) ->
          demand_branch engine st env id all branches
            (Term.constructor_info st constructor).Term.ordinal fields cells
            size remaining
      | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number)
        when st.nat_zero >= 0 ->
          if Term.natural_zero number then
            demand_branch engine st env id all branches
              (Term.constructor_info st st.nat_zero).Term.ordinal [] cells size
              remaining
          else
            demand_branch engine st env id all branches
              (Term.constructor_info st st.nat_suc).Term.ordinal
              [ { Term.operand_raw = Term.VLit (Term.natural_pred number) } ]
              cells size remaining
      | _ -> demand_fallback engine st env id all)
  | Term.Demand_body { body; reads } ->
      let surplus = demand_values engine st env remaining in
      let values = demand_env engine st env cells reads in
      Term.enter st;
      let value = engine.leaf_body st id body values surplus in
      st.depth <- st.depth - 1;
      value
  | Term.Demand_stop -> demand_fallback engine st env id all

(* Mirror [run]'s [branch]. A leaf that only aliases the newest value is
   charged one step without [case_body]; the diagonal leaf stays with the
   ordinary call. *)
and demand_branch (engine : Operands.engine) st env id all branches ordinal
    fields cells size remaining =
  let[@tail_mod_cons] rec push = function
    | [] -> cells
    | field :: more -> Evaluated (Operands.force_operand st field) :: push more
  in
  match Iarray.get branches ordinal with
  | None -> demand_fallback engine st env id all
  | Some
      ( _,
        Term.Demand_alias { index = 0; rest = Term.Demand_body { body; reads } }
      ) -> (
      match body with
      | Term.App (Term.App (Term.Def target, Term.Var 0), Term.Var 2)
        when target = id ->
          demand_fallback engine st env id all
      | _ ->
          let value =
            match fields with
            | field :: _ -> Evaluated (Operands.force_operand st field)
            | [] -> Term.lookup cells 0
          in
          let surplus = demand_values engine st env remaining in
          let values = demand_env engine st env (value :: push fields) reads in
          Term.enter st;
          Term.tick st;
          let result =
            engine.apply_all st (engine.leaf_eval st id values body) surplus
          in
          st.depth <- st.depth - 1;
          result)
  | Some (count, subtree) ->
      demand_run engine st env id all subtree (push fields) (size + count)
        remaining

(* Evaluate every operand from right to left, as the ordinary collector
   does, and make the ordinary call. *)
and demand_fallback (engine : Operands.engine) st env id all =
  match demand_values engine st env all with
  | first :: rest ->
      engine.eval_application_from st [] [] 0 (Term.Def id) first rest
  | [] -> raise (Term.Internal "demand call without operands")

and demand_values (engine : Operands.engine) st env = function
  | [] -> []
  | cell :: more ->
      let rest = demand_values engine st env more in
      demand_force engine st env cell :: rest

and demand_env (engine : Operands.engine) st env cells reads =
  let[@tail_mod_cons] rec build index = function
    | [] -> []
    | cell :: more ->
        let value =
          if
            reads = -1
            || (index < Sys.int_size - 2 && reads land (1 lsl index) <> 0)
          then demand_force engine st env cell
          else
            match cell with
            | Evaluated value | Deferred { forced = This value; _ } -> value
            | Deferred { forced = Null; _ } -> unread
        in
        { Term.operand_raw = value } :: build (index + 1) more
  in

  build 0 cells

and demand_force (engine : Operands.engine) st env = function
  | Evaluated value -> value
  | Deferred cell -> (
      match cell.forced with
      | This value -> value
      | Null ->
          let value = engine.eval st env cell.operand in
          cell.forced <- This value;
          value)

let[@inline always] eval_index_or_apply engine st env term fn id x y arg apply =
  match checked_proof engine st env id arg with
  | This proof -> checked_index engine st env id x y proof
  | Null ->
      let head = if st.demand_depth > 0 then demand_head st term [] else -1 in
      if head >= 0 then demand_call engine st env head term []
      else apply engine st env fn (engine.eval st env arg) []

let[@inline] eager (st : Term.t) =
  st.demand_depth = 0 && st.operand_capture = None
  && not (Operands.rewriting_active st)

(* The outer operand has already been evaluated or discarded. Only an
   eager value can stand in for its earlier occurrence. Leave interval
   applications to the endpoint rule, which can skip entire prefixes. *)
let[@inline always] start_application (engine : Operands.engine) st env head
    operand value ordinary =
  match head with
  | Term.App
      (Term.App (Term.App ((Term.App _ as prefix), (Term.App _ as a)), b), x)
    when a == x && b == operand && value != unread && st.Term.faces.path < 0
         && eager st ->
      let prev = engine.eval st env x in
      engine.eval_application_from st env env 0 prefix prev
        [ value; prev; value ]
  | _ -> ordinary engine st env head value []

(* Readback can share alternating arguments of a stuck application.
   Evaluate right to left in the same environment, preserving every slot.
   Demand, capture and rewriting retain their ordinary per-operand paths. *)
let[@inline always] collect_argument (engine : Operands.engine) st env tail next
    head fn argument first rest =
  match (fn, argument) with
  | Term.App (Term.App (Term.App (prefix, a), b), x), y
    when x == a && y == b && eager st ->
      let last = engine.eval st env y in
      let prev = engine.eval st env x in
      engine.eval_application_from st env tail next prefix prev
        (last :: prev :: last :: first :: rest)
  | Term.App (Term.App (prefix, a), b), (Term.App _ as x)
    when x == a && eager st ->
      let last = engine.eval st env x in
      let prev = engine.eval st env b in
      engine.eval_application_from st env tail next prefix last
        (prev :: last :: first :: rest)
  | _ when st.demand_depth > 0 && maybe_costly argument ->
      demand_operand engine st env tail next head fn argument first rest
  | _ ->
      let value = engine.eval st env argument in
      engine.eval_application_from st env tail next fn value (first :: rest)
