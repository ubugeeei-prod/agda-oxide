module Expr = Synth_expr

type limits = {
  max_cost : int;
  max_candidates : int;
  max_steps : int;
  max_heads : int;
}

let default_limits =
  { max_cost = 100; max_candidates = 8; max_steps = 100_000; max_heads = 256 }

type candidate = { expr : Expr.t; text : string; cost : int }
type outcome = { candidates : candidate list; steps : int; exhausted : bool }

(* Agda.Mimer.Mimer.defaultCosts. A definition whose result type is a
   variable of its own type, such as [id], fits every goal; it costs as
   much as a definition and a fresh metavariable. *)
let cost_local = 3
let cost_constructor = 3
let cost_global = 10
let cost_polymorphic = 20
let cost_projection = 3
let cost_recursion = 10
let cost_new_meta = 10
let cost_hidden_meta = 1
let cost_lambda = 1
let cost_absurd = 3

exception Out_of_steps
exception Enough

(* What a type's result is, after its function arguments: a definition or
   datatype, or a variable bound by the type itself, which any goal fits. *)
type key = Head of int | Any

(* A definition in scope: its name, and how many outer slots of the context
   it takes as module parameters. *)
type global = { name : string; id : int; prefix : int }

type state = {
  core : Term.t;
  limits : limits;
  interrupt : unit -> bool;
  (* Names of the definitions around the goal. *)
  recursive : string list;
  mutable steps : int;
  (* The name in scope of each definition and constructor, the shortest
     when there are several. *)
  names : (int, global) Hashtbl.t;
  taken : (string, unit) Hashtbl.t;
  mutable globals : (key, global list) Hashtbl.t option;
  found : (string, unit) Hashtbl.t;
  mutable candidates : candidate list;
}

let spend st =
  if st.steps = 0 then raise Out_of_steps;
  st.steps <- st.steps - 1;
  if st.steps land 63 = 0 && st.interrupt () then raise Out_of_steps

let force st value = Eval.force st.core value
let instantiate st closure value = Eval.instantiate st.core closure value

(* A name Agda prints and reads back as itself. *)
(* Words that the lexer reads as keywords, which a scope can still bind,
   as the unnamed constructor of a record. *)
let keywords =
  [
    "abstract";
    "codata";
    "coinductive";
    "constructor";
    "data";
    "do";
    "eta-equality";
    "field";
    "forall";
    "hiding";
    "import";
    "in";
    "inductive";
    "infix";
    "infixl";
    "infixr";
    "instance";
    "interleaved";
    "let";
    "macro";
    "module";
    "mutual";
    "no-eta-equality";
    "opaque";
    "open";
    "overlap";
    "pattern";
    "postulate";
    "primitive";
    "private";
    "public";
    "quote";
    "quoteTerm";
    "record";
    "renaming";
    "rewrite";
    "syntax";
    "tactic";
    "to";
    "unfolding";
    "unquote";
    "unquoteDecl";
    "unquoteDef";
    "using";
    "variable";
    "where";
    "with";
  ]

let renderable name =
  name <> "" && name <> "_"
  && (not (String.contains name ' '))
  && (not (String.contains name '.'))
  && not (List.exists (String.equal name) keywords)

(* Names in scope, and the names one module deep, such as a record's
   fields [_∧_.fst] where only the record module is in scope. A shorter
   spelling wins, so an unqualified name is preferred. *)
let index_scope scope =
  let names = Hashtbl.create 256 and taken = Hashtbl.create 256 in
  let add id name prefix =
    match Hashtbl.find_opt names id with
    | Some (known : global)
      when String.length known.name < String.length name
           || String.length known.name = String.length name
              && String.compare known.name name <= 0 ->
        ()
    | _ -> Hashtbl.replace names id { name; id; prefix }
  in
  let entries qualifier scope =
    Scope.fold_names scope () (fun name entry () ->
        if renderable name then
          let spelled = qualifier ^ name in
          match entry.Scope.entity with
          | Session.Global { id; prefix; _ } -> add id spelled prefix
          | Session.Constructors uses ->
              List.iter
                (fun (use : Session.scoped_constructor) ->
                  add use.constructor spelled 0)
                uses
          | _ -> ())
  in
  Scope.fold_names scope () (fun name _ () -> Hashtbl.replace taken name ());
  entries "" scope;
  Scope.fold_modules scope () (fun name contents () ->
      if renderable name then entries (name ^ ".") contents);
  (names, taken)

(* The key of a closed or contextual type, after at most 64 arguments. *)
let key_of st type_ =
  let rec walk level value count =
    if count = 64 then None
    else
      match force st value with
      | Term.VPi (_, _, closure) ->
          walk (level + 1)
            (instantiate st closure (Term.VRigid (level, [])))
            (count + 1)
      | Term.VDef (id, _) -> Some (Head id)
      | Term.VSort _ | Term.VFlex _ -> None
      | _ -> Some Any
  in
  walk (1 lsl 40) type_ 0

let globals st =
  match st.globals with
  | Some table -> table
  | None ->
      let table = Hashtbl.create 64 in
      Hashtbl.iter
        (fun id (global : global) ->
          let entry = Term.global st.core id in
          match entry.Term.definition with
          | Term.Function _ | Term.Axiom | Term.Primitive _ -> (
              match key_of st entry.Term.type_value with
              | Some key ->
                  let known =
                    Option.value ~default:[] (Hashtbl.find_opt table key)
                  in
                  Hashtbl.replace table key (global :: known)
              | None -> ())
          | Term.Datatype _ | Term.Constructor _ -> ())
        st.names;
      (* A stable order: by name. *)
      Hashtbl.filter_map_inplace
        (fun _ entries ->
          Some
            (List.sort
               (fun (left : global) right ->
                 String.compare left.name right.name)
               entries))
        table;
      st.globals <- Some table;
      table

(* The visibilities of a type's leading binders, read from its syntax. *)
let rec visibilities = function
  | Term.Pi (binder, _, body) -> binder.Term.visibility :: visibilities body
  | _ -> []

let visibility = function
  | Term.Explicit -> Expr.Explicit
  | Term.Implicit -> Expr.Implicit
  | Term.Instance -> Expr.Instance

(* Whether the innermost binding of [name] is at [index]. *)
let resolves names index name =
  let rec go position = function
    | [] -> false
    | here :: rest ->
        if String.equal here name then position = index
        else go (position + 1) rest
  in
  renderable name && go 0 names

let global_usable names (global : global) =
  not (List.exists (String.equal global.name) names)

let fresh st names (binder : Term.binder) =
  let free name =
    renderable name
    && (not (Hashtbl.mem st.taken name))
    && not (List.exists (String.equal name) names)
  in
  if free binder.name then binder.name
  else
    let bases = [ "x"; "y"; "z"; "w" ] in
    match List.find_opt free bases with
    | Some name -> name
    | None ->
        let rec numbered n =
          let name = "x" ^ string_of_int n in
          if free name then name else numbered (n + 1)
        in
        numbered 1

let rec arguments st values = function
  | [] -> values
  | Term.EApp operand :: spine ->
      arguments st (Eval.force_operand st.core operand :: values) spine
  | Term.EProj _ :: _ -> raise (Term.Internal "projection")

let rec drop count list =
  if count = 0 then list
  else match list with [] -> [] | _ :: rest -> drop (count - 1) rest

(* Read a solved value back as source: variables, names in scope with their
   visible arguments, natural literals, and lambdas. *)
let rec of_term st names term =
  spend st;
  match term with
  | Term.Lam (binder, body) ->
      let name = fresh st names binder in
      Option.map
        (fun body -> Expr.Lambda (visibility binder.visibility, name, body))
        (of_term st (name :: names) body)
  | Term.Lit (Term.Nat value) -> Some (Expr.Natural value)
  | _ -> (
      let head, args = Term.spine_view [] term in
      let named head binders args =
        let rec visible binders args =
          match (binders, args) with
          | _, [] -> Some []
          | Term.Explicit :: binders, arg :: args | ([] as binders), arg :: args
            -> (
              match (of_term st names arg, visible binders args) with
              | Some arg, Some rest -> Some (arg :: rest)
              | _ -> None)
          | _ :: binders, _ :: args -> visible binders args
        in
        Option.map
          (fun visible -> Expr.Apply (Expr.Name head, visible))
          (visible binders args)
      in
      match head with
      | Term.Var index -> (
          match List.nth_opt names index with
          | Some name when resolves names index name -> named name [] args
          | _ -> None)
      | Term.Def id | Term.Con id -> (
          match Hashtbl.find_opt st.names id with
          | Some global when global_usable names global ->
              let entry = Term.global st.core id in
              let skipped =
                match entry.Term.definition with
                | Term.Constructor info -> info.Term.parameters
                | _ -> global.prefix
              in
              let args =
                match entry.Term.definition with
                | Term.Constructor _ -> args
                | _ -> drop global.prefix args
              in
              named global.name
                (drop skipped (visibilities entry.Term.type_))
                args
          | _ -> None)
      | _ -> None)

(* A component that refines a goal: its core term and type in the goal's
   context, and its rendering as the head of an application. *)
type head = {
  term : Term.term;
  type_ : Term.value;
  render : Expr.t list -> Expr.t option;
  cost : int;
}

let applied name = function
  | [] -> Some (Expr.Name name)
  | arguments -> Some (Expr.Apply (Expr.Name name, arguments))

let record_render fields arguments =
  if List.length fields = List.length arguments then
    Some (Expr.Record (List.combine fields arguments))
  else None

(* A field label in a record expression is never qualified. *)
let field_name st id =
  let name = (Term.global st.core id).Term.name in
  match String.rindex_opt name '.' with
  | Some dot -> String.sub name (dot + 1) (String.length name - dot - 1)
  | None -> name

let global_head st (ctx : Context.t) (global : global) cost =
  let prefix = min global.prefix ctx.level in
  let rec apply slot term type_ =
    if slot = prefix then Some (term, type_)
    else
      match force st type_ with
      | Term.VPi (_, _, closure) ->
          apply (slot + 1)
            (Term.App (term, Term.Var (ctx.level - 1 - slot)))
            (instantiate st closure (Context.slot_value st.core ctx slot))
      | _ -> None
  in
  Option.map
    (fun (term, type_) -> { term; type_; render = applied global.name; cost })
    (apply 0 (Term.Def global.id) (Term.global st.core global.id).type_value)

(* A function whose clauses are still being checked: the definition around
   the goal, or a member of its mutual block. A call is recursive; the
   termination checker decides it, so the search tries such calls last. *)
let in_progress st id =
  match (Term.global st.core id).Term.definition with
  | Term.Function { Term.tree = None; constant = None; _ } -> true
  | _ -> false

let constructor_heads st ctx goal =
  match goal with
  | Term.VDef (data, spine) -> (
      match (Term.global st.core data).Term.definition with
      | Term.Datatype info when info.Term.defined ->
          let parameters =
            Context.take info.parameters (arguments st [] spine)
          in
          Array.to_list info.constructors
          |> List.filter_map (fun id ->
                 let type_ =
                   List.fold_left
                     (fun type_ argument ->
                       match force st type_ with
                       | Term.VPi (_, _, closure) ->
                           instantiate st closure argument
                       | _ -> raise (Term.Internal "constructor parameters"))
                     (Term.global st.core id).Term.type_value parameters
                 in
                 let render =
                   match Hashtbl.find_opt st.names id with
                   | Some global when global_usable ctx.Context.names global ->
                       Some (applied global.name)
                   | _ when info.record ->
                       Some
                         (record_render
                            (List.map (field_name st)
                               (Array.to_list info.projections)))
                   | _ -> None
                 in
                 Option.map
                   (fun render ->
                     {
                       term = Term.Con id;
                       type_;
                       render;
                       cost = cost_constructor;
                     })
                   render)
      | _ -> [])
  | _ -> []

let goal_key goal =
  match goal with Term.VDef (id, _) -> Some (Head id) | _ -> None

let local_heads st (ctx : Context.t) key =
  ctx.types
  |> List.mapi (fun index type_ -> (index, type_))
  |> List.filter_map (fun (index, type_) ->
         match List.nth_opt ctx.names index with
         | Some name when resolves ctx.names index name -> (
             match key_of st type_ with
             | Some Any -> Some (index, name, type_)
             | Some (Head id) when Some (Head id) = key ->
                 Some (index, name, type_)
             | _ -> None)
         | _ -> None)
  |> List.map (fun (index, name, type_) ->
         {
           term = Term.Var index;
           type_;
           render = applied name;
           cost = cost_local;
         })

let heads st ctx goal =
  let key = goal_key goal in
  let locals = local_heads st ctx key in
  let constructors = constructor_heads st ctx goal in
  let table = globals st in
  let usable cost entries =
    List.filter_map
      (fun (global : global) ->
        if global_usable ctx.Context.names global then
          let cost =
            match (Term.global st.core global.id).Term.projection_status with
            | Term.Projection_at _ -> cost_projection
            | Term.No_projection | Term.Projection_candidate ->
                if
                  in_progress st global.id
                  || List.exists (String.equal global.name) st.recursive
                then cost + cost_recursion
                else cost
          in
          global_head st ctx global cost
        else None)
      entries
  in
  let keyed =
    match key with
    | Some key ->
        usable cost_global
          (Option.value ~default:[] (Hashtbl.find_opt table key))
    | None -> []
  in
  let polymorphic =
    usable cost_polymorphic
      (Option.value ~default:[] (Hashtbl.find_opt table Any))
  in
  let rec take count = function
    | [] -> []
    | _ when count = 0 -> []
    | head :: rest -> head :: take (count - 1) rest
  in
  let definitions =
    List.stable_sort
      (fun (left : head) right -> Int.compare left.cost right.cost)
      (keyed @ polymorphic)
  in
  locals @ constructors @ take st.limits.max_heads definitions

let empty_datatype st domain =
  match force st domain with
  | Term.VDef (id, _) -> (
      match (Term.global st.core id).Term.definition with
      | Term.Datatype info ->
          info.Term.defined && (not info.record)
          && Array.length info.constructors = 0
      | _ -> false)
  | _ -> false

let trial st run = ignore (Unify.trial ~commit:false st.core run)

(* [solve st ctx goal budget k] calls [k expr term remaining] for each
   expression of type [goal] in [ctx] whose cost fits [budget]. *)
let rec solve st (ctx : Context.t) goal budget k =
  spend st;
  match force st goal with
  | Term.VPi (binder, domain, closure) when budget >= cost_lambda ->
      let vis = visibility binder.visibility in
      if empty_datatype st domain && budget >= cost_absurd then
        k (Expr.Absurd_lambda vis)
          (Context.fresh_meta st.core ctx)
          (budget - cost_absurd);
      let name = fresh st ctx.names binder in
      let binder = { binder with Term.name } in
      let inner = Context.bind st.core ctx name binder domain in
      solve st inner
        (instantiate st closure (Term.VRigid (ctx.level, [])))
        (budget - cost_lambda)
        (fun body term remaining ->
          k (Expr.Lambda (vis, name, body)) (Term.Lam (binder, term)) remaining)
  | Term.VPi _ | Term.VFlex _ | Term.VSort _ -> ()
  | goal ->
      List.iter
        (fun head ->
          if head.cost <= budget then attempt st ctx goal budget k head)
        (heads st ctx goal)

(* Apply a component to fresh metavariables, unify its result with the goal,
   and solve its visible arguments from left to right. *)
and attempt st ctx goal budget k head =
  spend st;
  try
    trial st (fun () ->
        let rec spine term type_ cost subgoals count =
          match force st type_ with
          | Term.VPi (binder, domain, closure) when count < 64 ->
              let meta = Context.fresh_meta st.core ctx in
              let value = Context.eval st.core ctx meta in
              let explicit = binder.Term.visibility = Term.Explicit in
              spine
                (Term.App (term, meta))
                (instantiate st closure value)
                (if explicit then cost else cost + cost_hidden_meta)
                (if explicit then (value, domain) :: subgoals else subgoals)
                (count + 1)
          | result -> (term, result, cost, List.rev subgoals)
        in
        let term, result, cost, subgoals =
          spine head.term head.type_ head.cost [] 0
        in
        (* A visible argument's cost is charged when it is solved. *)
        if cost <= budget then (
          Unify.equate_types st.core
            ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
            ctx.Context.level result goal;
          arguments_of st ctx head term subgoals [] (budget - cost) k))
  with Term.Internal _ | Term.Invalid_function_sort -> ()

and arguments_of st ctx head term subgoals done_ budget k =
  match subgoals with
  | [] -> (
      match head.render (List.rev done_) with
      | Some expr -> k expr term budget
      | None -> ())
  | (value, domain) :: rest -> (
      let solved =
        match force st value with
        | Term.VFlex _ -> None
        | solved ->
            of_term st ctx.Context.names (Eval.quote st.core ctx.level solved)
      in
      match solved with
      | Some argument ->
          arguments_of st ctx head term rest (argument :: done_) budget k
      | None ->
          if budget >= cost_new_meta then
            solve st ctx domain (budget - cost_new_meta)
              (fun argument argument_term remaining ->
                try
                  trial st (fun () ->
                      Unify.equate st.core ctx.level value
                        (Context.eval st.core ctx argument_term);
                      arguments_of st ctx head term rest (argument :: done_)
                        remaining k)
                with Term.Internal _ | Term.Invalid_function_sort -> ()))

let record st limit expr remaining =
  match Expr.render expr with
  | exception Expr.Too_long -> ()
  | text ->
      if not (Hashtbl.mem st.found text) then (
        Hashtbl.replace st.found text ();
        st.candidates <-
          { expr; text; cost = limit - remaining } :: st.candidates;
        if List.length st.candidates >= st.limits.max_candidates then
          raise Enough)

let compare_candidates (left : candidate) (right : candidate) =
  match Int.compare left.cost right.cost with
  | 0 -> (
      match Int.compare (Expr.size left.expr) (Expr.size right.expr) with
      | 0 -> String.compare left.text right.text
      | order -> order)
  | order -> order

let search ?(limits = default_limits) ?(interrupt = fun () -> false)
    ?(recursive = []) (goal : Elab.goal) =
  if
    limits.max_cost < 0 || limits.max_candidates < 0 || limits.max_steps < 0
    || limits.max_heads < 0
  then invalid_arg "Synth.search: negative limit";
  let core = goal.Session.goal_core in
  let names, taken = index_scope goal.goal_scope in
  let st =
    {
      core;
      limits;
      interrupt;
      recursive;
      steps = limits.max_steps;
      names;
      taken;
      globals = None;
      found = Hashtbl.create 16;
      candidates = [];
    }
  in
  let exhausted =
    if limits.max_candidates = 0 then false
    else
      try
        let rec deepen limit =
          solve st goal.goal_ctx goal.goal_type limit (fun expr _ remaining ->
              record st limit expr remaining);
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
