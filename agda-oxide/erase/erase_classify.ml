module Ir = Erase_ir
module Context = Erase_context
module Relevance = Erase_relevance
module Primitives = Erase_primitives

let refuse, spend, name, definition = Context.(refuse, spend, name, definition)

let ends_in_sort, pi_count, drop_binders =
  Relevance.(ends_in_sort, pi_count, drop_binders)

let telescope_mask, retained_count = Relevance.(telescope_mask, retained_count)

(* {1 Constructors} *)

let constructor_class (ctx : Context.context) id (info : Term.constructor) type_
    =
  let fields = info.fields in
  let field_type = drop_binders info.parameters type_ in
  let mask = telescope_mask ctx fields field_type in
  let data = Context.datatype_info ctx info.datatype in
  if Check.Hir.rewrites ctx.checked id then
    refuse (name ctx id ^ " has active rewrite rules");
  let shape =
    match (ctx.natural, ctx.boolean) with
    | Some (zero, _), _ when id = zero -> Ir.Natural_zero
    | Some (_, suc), _ when id = suc -> Ir.Natural_suc
    | _, Some (false_, _) when id = false_ -> Ir.Boolean_constructor false
    | _, Some (_, true_) when id = true_ -> Ir.Boolean_constructor true
    | _ ->
        if data.record then (
          let names = Relevance.record_fields ctx info.datatype in
          Array.iteri
            (fun field name -> if name = None then mask.(field) <- true)
            names;
          Ir.Record
            { datatype = info.datatype; names = Relevance.retained names })
        else
          Ir.Tagged
            {
              datatype = info.datatype;
              tag = info.ordinal;
              fields = retained_count mask;
            }
  in
  Context.Constructor_def { arity = fields; mask; shape }

(* {1 Functions} *)

(* A point-free definition gets its argument count and mask from its type.
   Follow visible, closed aliases to that telescope. Applied unary aliases
   can also close over their domain and result types. *)
let pointfree_telescope (ctx : Context.context) type_ tree =
  match (type_, tree) with
  | (Term.Def _ | Term.App _), Term.Body _ ->
      let rec expose remaining = function
        | Term.Pi _ as telescope -> telescope
        | Term.Def alias when remaining > 0 -> (
            match Check.Hir.definition ctx.checked alias with
            | _, Term.Function { tree = Some (Term.Body body); _ }
              when not (Check.Hir.rewrites ctx.checked alias) ->
                spend ctx;
                expose (remaining - 1) body
            | _ -> type_)
        | Term.App _ as applied when remaining > 0 -> (
            spend ctx;
            let steps = min remaining ctx.fuel in
            match Check.Hir.pi_type ctx.checked ~steps applied with
            | Ok (Some (binder, Term.VDef (domain, []), Term.VDef (result, [])))
              ->
                (* Elaboration metadata can refer to the alias environment. *)
                let binder =
                  {
                    binder with
                    tactic = None;
                    transport_levels = Term.Unknown_levels;
                  }
                in
                Term.Pi (binder, Term.Def domain, Term.Def result)
            | Ok _ | Error `Exhausted -> type_)
        | _ -> type_
      in
      expose 1024 type_
  | _ -> type_

(* The most arguments any path of a case tree binds. A path that binds fewer
   applies its body to the remaining parameters. *)
let tree_arity tree =
  let rec arity = function
    | Term.Bind rest -> 1 + arity rest
    | Term.Bound (_, rest) -> arity rest
    | Term.Split { branches; _ } ->
        Iarray.fold_left
          (fun found branch ->
            match branch with
            | None -> found
            | Some (_, subtree) -> max found (arity subtree))
          0 branches
    | Term.Split_literal { cases; fallback; _ } ->
        Iarray.fold_left
          (fun found (_, subtree) -> max found (arity subtree))
          (arity fallback) cases
    | Term.Body _ | Term.Copattern _ | Term.Unreachable -> 0
  in
  arity tree

(* A function that splits a Boolean argument and returns one of its other
   arguments, such as [if_then_else_]. Evaluating both of those arguments
   first, as a strict call would, can repeat the work of every recursive call
   inside them, so a saturated call selects one lazily instead. *)
type selector = {
  scrutinee : int;  (** The position of the Boolean argument. *)
  on_false : int;  (** The position of the argument that [false] chooses. *)
  on_true : int;
}

let boolean_selector (ctx : Context.context) ~arity tree =
  let rec binds count = function
    | Term.Bind rest -> binds (count + 1) rest
    | rest -> (count, rest)
  in
  (* A branch may bind the remaining arguments before returning one; the
     split has no fields, so the environment then holds every argument. *)
  let chosen = function
    | Some (0, subtree) -> (
        match binds 0 subtree with
        | _, Term.Body (Term.Var index) when index < arity ->
            Some (arity - 1 - index)
        | _ -> None)
    | _ -> None
  in
  match (binds 0 tree, ctx.boolean) with
  | ( (count, Term.Split { slot; data; branches = [: first; second :]; _ }),
      Some (false_, _) )
    when slot < count && Context.boolean_datatype ctx data -> (
      let total branch =
        match branch with
        | Some (0, subtree) -> count + fst (binds 0 subtree)
        | _ -> -1
      in
      match (chosen first, chosen second) with
      | Some first_chosen, Some second_chosen
        when total first = arity && total second = arity ->
          let on_false, on_true =
            if Context.constructor_tag ctx false_ = 0 then
              (first_chosen, second_chosen)
            else (second_chosen, first_chosen)
          in
          Some { scrutinee = slot; on_false; on_true }
      | _ -> None)
  | _ -> None

(* {1 Definitions} *)

(* The number of arguments of a function with clauses and which of them are
   erased. Eta-expand to the type's arity, so an alias such as
   [_++_ = primStringAppend] is a function of two arguments. *)
let function_class (ctx : Context.context) type_ tree =
  let type_ = pointfree_telescope ctx type_ tree in
  let arity = max (tree_arity tree) (pi_count type_) in
  let mask = telescope_mask ctx arity type_ in
  match boolean_selector ctx ~arity tree with
  | Some { scrutinee; on_false; on_true } ->
      Context.Selector { arity; mask; scrutinee; on_false; on_true }
  | None -> Context.Function_def { arity; mask }

let builtin_class ctx type_ tree builtin =
  let arity = Option.fold ~none:2 ~some:tree_arity tree in
  let mask = telescope_mask ctx arity type_ in
  Context.Builtin_op { arity; mask; op = Primitives.builtin_op builtin }

(* A postulate runs its foreign binding, which the program then trusts. *)
let axiom_class (ctx : Context.context) full =
  match Hashtbl.find_opt ctx.foreign full with
  | Some code ->
      if not (List.mem full ctx.trusted) then ctx.trusted <- full :: ctx.trusted;
      Context.Foreign_def code
  | None ->
      refuse ("the postulate " ^ full ^ " has no {-# COMPILE JS #-} binding")

let definition_class (ctx : Context.context) id =
  let type_, def = definition ctx id in
  let full = name ctx id in
  match def with
  | Term.Datatype _ -> Context.Type_like
  | _ when ends_in_sort type_ -> Context.Type_like
  | (Term.Function _ | Term.Axiom | Term.Primitive _)
    when Relevance.proof_type ctx type_ ->
      Context.Type_like
  | Term.Constructor info -> constructor_class ctx id info type_
  | Term.Primitive primitive -> Primitives.classify ctx id type_ primitive
  | Term.Function { builtin = Some builtin; tree; _ } ->
      builtin_class ctx type_ tree builtin
  | Term.Function { tree = Some tree; _ } ->
      if Check.Hir.rewrites ctx.checked id then
        refuse (full ^ " has active rewrite rules");
      function_class ctx type_ tree
  | Term.Function { tree = None; _ } ->
      refuse (full ^ " has no clauses to compile")
  | Term.Axiom -> axiom_class ctx full

let classify (ctx : Context.context) id =
  match Hashtbl.find_opt ctx.classes id with
  | Some found -> found
  | None ->
      let found =
        if id = Term.erased then Context.Erased_def else definition_class ctx id
      in
      Hashtbl.replace ctx.classes id found;
      found

(* {1 Applications} *)

let apply_rest head rest =
  match (head, rest) with
  | _, [] -> head
  | Ir.Erased, _ -> Ir.Erased
  | Ir.Apply (inner, before), _ ->
      Ir.Apply (inner, before @ List.map (fun a -> a ()) rest)
  | _ -> Ir.Apply (head, List.map (fun a -> a ()) rest)

(* Take [arity] arguments, skipping erased ones, eta-expanding a partial
   application, and apply the result to any further arguments. *)
let saturate ctx ~arity ~mask args build =
  let rec take index args kept =
    if index = arity then apply_rest (build (List.rev kept)) args
    else
      match args with
      | argument :: rest ->
          take (index + 1) rest
            (if mask.(index) then kept else argument () :: kept)
      | [] ->
          let local = Context.fresh ctx in
          Ir.Lambda
            ( local,
              take (index + 1) []
                (if mask.(index) then kept else Ir.Local local :: kept) )
  in
  take 0 args []
