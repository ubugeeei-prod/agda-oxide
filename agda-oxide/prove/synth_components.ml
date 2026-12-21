(* The components a proof search refines a goal with, after Agda's Mimer:
   locals and projections of locals, constructors, definitions in scope,
   and recursive calls. *)

module Expr = Synth_expr
module Scope = Synth_scope

type global = Scope.global = { name : string; id : int; prefix : int }

let resolves, global_usable, visibilities, visibility =
  Scope.(resolves, global_usable, visibilities, visibility)

(* Agda.Mimer.Mimer.defaultCosts. A definition whose result type is a
   variable of its own type, such as [id], fits every goal; it costs as
   much as a definition and a fresh metavariable. *)
let cost_local = 3
let cost_constructor = 3
let cost_global = 10
let cost_polymorphic = 20
let cost_projection = 3

(* Mimer's costRecCall, for a call of the definition being checked that
   passes a structurally smaller variable. *)
let cost_recursive_call = 8
let cost_new_meta = 10
let cost_hidden_meta = 1
let cost_lambda = 1
let cost_absurd = 3

(* What a type's result is, after its function arguments: a definition or
   datatype, a variable of the context, or a variable bound by the type
   itself, which any goal fits. *)
type key = Head of int | Var of int | Any

(* Levels from here on stand for variables a type binds itself. *)
let bound = 1 lsl 40

(* What the components read: the checker state at the goal, the names in
   scope, and the clause around the goal. [spend] charges one search step. *)
type env = {
  core : Term.t;
  names : (int, global) Hashtbl.t;
  taken : (string, unit) Hashtbl.t;
  (* Names of the definitions around the goal. *)
  recursive : string list;
  (* Levels of the variables the clause's patterns bind under a
     constructor: a recursive call must pass one of them. *)
  mutable smaller : int list;
  (* Names the user listed in the goal, as Agda's auto hints: each costs
     as much as a definition whose result has the goal's head. *)
  hints : string list;
  max_heads : int;
  spend : unit -> unit;
  mutable globals : (key, global list) Hashtbl.t option;
}

let force st value = Eval.force st.core value
let instantiate st closure value = Eval.instantiate st.core closure value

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
      | Term.VRigid (level, _) when level < bound -> Some (Var level)
      | Term.VSort _ -> None
      (* A variable the search bound at a domain still unknown. *)
      | Term.VFlex _ -> Some Any
      | _ -> Some Any
  in
  walk bound type_ 0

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
  st.spend ();
  match term with
  | Term.Lam (binder, body) ->
      let name = Scope.fresh st.taken names binder in
      Option.map
        (fun body -> Expr.Lambda (visibility binder.visibility, name, body))
        (of_term st (name :: names) body)
  | Term.Lit (Term.Nat value) -> Some (Expr.Natural value)
  | Term.Pi (binder, domain, body) ->
      let vis = visibility binder.Term.visibility in
      Option.bind (of_term st names domain) (fun domain ->
          if Term.free_in 0 body then
            let name = Scope.fresh st.taken names binder in
            Option.map
              (fun body -> Expr.Pi (vis, Some name, domain, body))
              (of_term st (name :: names) body)
          else
            Option.map
              (fun body -> Expr.Pi (vis, None, domain, body))
              (of_term st ("" :: names) body))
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
  recursive : bool;
      (** A call of a definition being checked, offered only when one of its
          arguments is a smaller variable. *)
  path : global list;
      (** Projections applied in turn to the component, once it is applied to
          all its arguments. *)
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
    (fun (term, type_) ->
      {
        term;
        type_;
        render = applied global.name;
        cost;
        recursive = false;
        path = [];
      })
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
                       recursive = false;
                       path = [];
                     })
                   render)
      | _ -> [])
  | _ -> []

let goal_key goal =
  match goal with
  | Term.VDef (id, _) | Term.VBlocked (id, _, _) -> Some (Head id)
  | Term.VRigid (level, _) -> Some (Var level)
  | _ -> None

(* The result of a type after at most 64 arguments, each a variable no
   context binds. *)
let result_of st type_ =
  let rec walk level value count =
    match force st value with
    | Term.VPi (_, _, closure) when count < 64 ->
        walk (level + 1)
          (instantiate st closure (Term.VRigid (level, [])))
          (count + 1)
    | result -> result
  in
  walk (2 * bound) type_ 0

(* A record type whose fields have projections. *)
let record_of st value =
  match force st value with
  | Term.VDef (id, spine) -> (
      match (Term.global st.core id).Term.definition with
      | Term.Datatype info
        when info.Term.defined && info.record
             && Array.length info.projections > 0 ->
          Some (info, Context.take info.parameters (arguments st [] spine))
      | _ -> None)
  | _ -> None

(* A projection's type at a record's parameters and value. *)
let field_type st projection parameters record =
  let type_ =
    List.fold_left
      (fun type_ argument ->
        match force st type_ with
        | Term.VPi (_, _, closure) -> instantiate st closure argument
        | _ -> raise (Term.Internal "projection parameters"))
      (Term.global st.core projection).Term.type_value parameters
  in
  match force st type_ with
  | Term.VPi (_, _, closure) -> instantiate st closure record
  | _ -> raise (Term.Internal "projection")

(* Mimer's projections of a component: for a value of a record type, each
   field, and the fields of those fields, at most [depth] deep. Each path
   comes with the type it ends at, for the goal's key. *)
let rec projections st names depth type_ =
  if depth = 0 then []
  else
    match record_of st (result_of st type_) with
    | None -> []
    | Some (info, parameters) ->
        Array.to_list info.Term.projections
        |> List.concat_map (fun id ->
               match Hashtbl.find_opt st.names id with
               | Some global when global_usable names global ->
                   let field =
                     field_type st id parameters
                       (Term.VRigid ((2 * bound) - depth, []))
                   in
                   ([ global ], field)
                   :: List.map
                        (fun (path, last) -> (global :: path, last))
                        (projections st names (depth - 1) field)
               | _ -> [])

let fits st key type_ =
  match key_of st type_ with
  | Some Any -> true
  | Some known -> Some known = key
  | None -> false

(* Locals whose type can have the goal's head, then the projections of
   locals that can, cheapest first. *)
let local_heads st (ctx : Context.t) key =
  let locals =
    ctx.types
    |> List.mapi (fun index type_ -> (index, type_))
    |> List.filter_map (fun (index, type_) ->
           match List.nth_opt ctx.names index with
           | Some name when resolves ctx.names index name ->
               Some (index, name, type_)
           | _ -> None)
  in
  let local (index, name, type_) path cost =
    {
      term = Term.Var index;
      type_;
      render = applied name;
      cost;
      recursive = false;
      path;
    }
  in
  let direct =
    List.filter_map
      (fun ((_, _, type_) as entry) ->
        if fits st key type_ then Some (local entry [] cost_local) else None)
      locals
  in
  let projected =
    List.concat_map
      (fun ((_, _, type_) as entry) ->
        List.filter_map
          (fun (path, last) ->
            if fits st key last then
              Some
                (local entry path
                   (cost_local + (cost_projection * List.length path)))
            else None)
          (projections st ctx.Context.names 3 type_))
      locals
  in
  direct
  @ List.stable_sort
      (fun (left : head) right -> Int.compare left.cost right.cost)
      projected

(* Locals whose type has the given shape, as components without
   arguments. *)
let locals_where st (ctx : Context.t) shape =
  ctx.types
  |> List.mapi (fun index type_ -> (index, type_))
  |> List.filter_map (fun (index, type_) ->
         match List.nth_opt ctx.names index with
         | Some name
           when resolves ctx.names index name && shape (force st type_) ->
             Some
               {
                 term = Term.Var index;
                 type_;
                 render = applied name;
                 cost = cost_local;
                 recursive = false;
                 path = [];
               }
         | _ -> None)

(* Locals whose type is a sort, for a type argument nothing determined. *)
let type_locals st ctx =
  locals_where st ctx (function Term.VSort _ -> true | _ -> false)

(* Locals of a function type, for a goal of a function type. *)
let function_locals st ctx =
  locals_where st ctx (function Term.VPi _ -> true | _ -> false)

let heads st ctx goal =
  let key = goal_key goal in
  let locals = local_heads st ctx key in
  let constructors = constructor_heads st ctx goal in
  let table = globals st in
  let usable cost entries =
    List.filter_map
      (fun (global : global) ->
        if global_usable ctx.Context.names global then
          let recursive =
            in_progress st global.id
            || List.exists (String.equal global.name) st.recursive
          in
          let projection =
            match (Term.global st.core global.id).Term.projection_status with
            | Term.Projection_at _ -> true
            | Term.No_projection | Term.Pattern_projection
            | Term.Projection_candidate ->
                false
          in
          let cost =
            if recursive then cost_recursive_call
            else if List.exists (String.equal global.name) st.hints then
              min cost cost_global
            else cost
          in
          (* Projections apply to locals only, as in Mimer. Without a
             smaller variable no recursive call can decrease. *)
          if projection || (recursive && st.smaller = []) then None
          else
            Option.map
              (fun head -> { head with recursive })
              (global_head st ctx global cost)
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
  locals @ constructors @ take st.max_heads definitions

(* A type that is a function's application its clauses do not reduce yet,
   such as [∥ a ∥] at an unsolved [a]. *)
let stuck st type_ =
  match force st type_ with
  | Term.VBlocked _ -> true
  | Term.VDef (id, _) -> (
      match (Term.global st.core id).Term.definition with
      | Term.Function _ -> true
      | _ -> false)
  | _ -> false

let empty_datatype st domain =
  match force st domain with
  | Term.VDef (id, _) -> (
      match (Term.global st.core id).Term.definition with
      | Term.Datatype info ->
          info.Term.defined && (not info.record)
          && Array.length info.constructors = 0
      | _ -> false)
  | _ -> false

(* Apply a projection to a term whose type is a record: the term and the
   field's type. *)
let project st (ctx : Context.t) term type_ (projection : global) =
  match record_of st type_ with
  | Some (_, parameters) ->
      let record = Context.eval st.core ctx term in
      let projected =
        List.fold_left
          (fun head parameter ->
            Term.App (head, Eval.quote st.core ctx.level parameter))
          (Term.Def projection.id) parameters
      in
      (Term.App (projected, term), field_type st projection.id parameters record)
  | None -> raise (Term.Internal "projection of a non-record")

(* Render a component's visible arguments, the first [visible] of them its
   own, then each projection of its path with its own arguments. *)
let render_path render visible groups arguments =
  let rec split count = function
    | argument :: rest when count > 0 ->
        let mine, others = split (count - 1) rest in
        (argument :: mine, others)
    | rest -> ([], rest)
  in
  let own, rest = split visible arguments in
  let rec project expr rest = function
    | [] -> Some expr
    | (name, count) :: groups ->
        let mine, rest = split count rest in
        project (Expr.Apply (Expr.Name name, expr :: mine)) rest groups
  in
  Option.bind (render own) (fun expr -> project expr rest groups)

(* The variables the innermost bindings of [names] in the goal's context
   stand for. A pattern variable can be bound to another slot's value. *)
let levels st (ctx : Context.t) names =
  List.filter_map
    (fun name ->
      let rec find index = function
        | [] -> None
        | here :: rest ->
            if String.equal here name then Some index else find (index + 1) rest
      in
      match find 0 ctx.names with
      | Some index -> (
          match force st (Context.eval st.core ctx (Term.Var index)) with
          | Term.VRigid (level, []) -> Some level
          | _ -> None)
      | None -> None)
    names
