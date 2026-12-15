module Ir = Erase_ir
module Classification = Erase_classify

let refuse, fresh, spend, name, definition =
  Classification.(refuse, fresh, spend, name, definition)

let canonical, uninspected, datatype_of, erasable, datatype_info =
  Classification.(canonical, uninspected, datatype_of, erasable, datatype_info)

let natural_datatype, boolean_datatype, record_fields =
  Classification.(natural_datatype, boolean_datatype, record_fields)

let classify, constructor_tag, retained_count, enqueue, apply_rest, saturate =
  Classification.
    (classify, constructor_tag, retained_count, enqueue, apply_rest, saturate)

let literal ctx literal : Ir.expr =
  match literal with
  | Core.Nat n -> Ir.Literal (Ir.Natural (string_of_int n))
  | Core.Wide_nat n -> Ir.Literal (Ir.Natural (Natural.to_string n))
  | Core.Text (bytes, start) ->
      Ir.Literal (Ir.Text (Core.text_contents bytes start))
  | Core.Character scalar -> Ir.Literal (Ir.Character scalar)
  | Core.Word { high; low } -> Ir.Literal (Ir.Word (Core.word_text ~high ~low))
  | Core.Float x -> Ir.Literal (Ir.Float x)
  | Core.Name _ | Core.Metavariable _ ->
      ignore ctx;
      refuse "reflected names and metavariables are not compiled"

let atomic (expression : Ir.expr) =
  match expression with
  | Ir.Local _ | Ir.Erased | Ir.Literal _ | Ir.Constant _ | Ir.Foreign _ -> true
  | _ -> false

let rec lookup env index =
  match env with
  | value :: rest -> if index = 0 then value else lookup rest (index - 1)
  | [] -> refuse "a variable outside its scope"

let rec lower (ctx : Classification.context) env term : Ir.expr =
  lower_spine ctx env term []

and lower_spine ctx env term args =
  spend ctx;
  match term with
  | Core.App (fn, argument) ->
      lower_spine ctx env fn ((fun () -> lower ctx env argument) :: args)
  | Core.Var index -> apply_rest (lookup env index) args
  | Core.Lam (_, body) -> (
      match args with
      | argument :: rest ->
          let value = argument () in
          if atomic value then apply_rest (lower ctx (value :: env) body) rest
          else
            let local = fresh ctx in
            apply_rest
              (Ir.Apply
                 ( Ir.Lambda (local, lower ctx (Ir.Local local :: env) body),
                   [ value ] ))
              rest
      | [] ->
          let local = fresh ctx in
          Ir.Lambda (local, lower ctx (Ir.Local local :: env) body))
  | Core.Def id -> global ctx id args
  | Core.Con id -> global ctx id args
  | Core.Meta meta -> (
      match Check.Hir.meta_term ctx.checked meta with
      | Some solution -> lower_spine ctx [] solution args
      | None -> refuse "an unsolved metavariable")
  | Core.Lit value -> apply_rest (literal ctx value) args
  | Core.Pi _ | Core.Sort _ -> Ir.Erased
  | Core.Proj (record, field, projection) ->
      let value = lower ctx env record in
      apply_rest (project ctx value field projection) args

and project ctx value field projection =
  match value with
  | Ir.Erased ->
      (* Projecting an erased record is an inspection too. *)
      (match definition ctx projection with
      | type_, _ -> (
          let rec record_of = function
            | Core.Pi (binder, domain, codomain) ->
                if binder.Core.visibility = Core.Explicit then head domain
                else record_of codomain
            | _ -> None
          and head = function
            | Core.Def id -> Some id
            | Core.App (fn, _) -> head fn
            | _ -> None
          in
          match record_of type_ with
          | Some data -> Hashtbl.replace ctx.inspected (canonical ctx data) ()
          | None -> ()));
      Ir.Erased
  | _ -> (
      let data =
        match definition ctx projection with
        | type_, _ -> (
            let rec record_of = function
              | Core.Pi (binder, domain, codomain) ->
                  if binder.Core.visibility = Core.Explicit then head domain
                  else record_of codomain
              | _ -> None
            and head = function
              | Core.Def id -> Some id
              | Core.App (fn, _) -> head fn
              | _ -> None
            in
            match record_of type_ with
            | Some data -> data
            | None -> refuse "projection without a record type")
      in
      Hashtbl.replace ctx.inspected (canonical ctx data) ();
      let names = record_fields ctx data in
      match if field < Array.length names then names.(field) else None with
      | Some name ->
          (* The position counts only the retained fields before it. *)
          let position = ref 0 in
          for earlier = 0 to field - 1 do
            if names.(earlier) <> None then incr position
          done;
          Ir.Field (value, !position, name)
      | None -> Ir.Erased)

and global ctx id args =
  match classify ctx id with
  | Classification.Type_like | Classification.Erased_def -> Ir.Erased
  | Classification.Foreign_def code -> apply_rest (Ir.Foreign code) args
  | Classification.Selector { arity; scrutinee; on_false; on_true; _ }
    when List.length args >= arity ->
      let nth index = (List.nth args index) () in
      let condition = nth scrutinee in
      let written =
        { Ir.condition = scrutinee; if_true = on_true; if_false = on_false }
      in
      let chosen = Ir.If (condition, nth on_true, nth on_false, written) in
      apply_rest chosen (List.filteri (fun index _ -> index >= arity) args)
  | Classification.Selector { arity; mask; _ }
  | Classification.Function_def { arity; mask } ->
      enqueue ctx id;
      if retained_count mask = 0 then
        saturate ctx ~arity ~mask args (fun _ -> Ir.Constant id)
      else saturate ctx ~arity ~mask args (fun kept -> Ir.Call (id, kept))
  | Classification.Builtin_op { arity; mask; op } ->
      saturate ctx ~arity ~mask args (fun kept -> Ir.Primitive (op, kept))
  | Classification.Constructor_def { arity; mask; shape } ->
      saturate ctx ~arity ~mask args (fun kept -> Ir.Construct (shape, kept))
  | Classification.Proof { arity; refl } ->
      let mask = Array.make arity true in
      saturate ctx ~arity ~mask args (fun _ -> global ctx refl [])

(* {2 Case trees} *)

type tree_scope = {
  self : int;
  arity : int;
  mask : bool array;
  parameters : int array;
  mutable loops : bool;
}

let parameter_value scope index =
  if scope.mask.(index) then Ir.Erased else Ir.Local scope.parameters.(index)

let tail ctx scope env term =
  let rec spine term args =
    match term with
    | Core.App (fn, argument) -> spine fn (argument :: args)
    | Core.Def id when id = scope.self && List.length args = scope.arity ->
        let kept =
          List.filteri (fun index _ -> not scope.mask.(index)) args
          |> List.map (lower ctx env)
        in
        if kept = [] then None
        else (
          scope.loops <- true;
          Some (Ir.Again kept))
    | _ -> None
  in
  match spine term [] with
  | Some again -> again
  | None -> Ir.Return (lower ctx env term)

let bind_value ctx value rest =
  if atomic value then rest value
  else
    let local = fresh ctx in
    Ir.Let (local, value, rest (Ir.Local local))

let scrutinee_local env size slot =
  if slot < 0 || slot >= size then
    refuse "a split outside the case tree's scope";
  lookup env (size - 1 - slot)

let count_fields present =
  List.fold_left (fun acc (_, (count, _)) -> acc + count) 0 present

let rec lower_tree (ctx : Classification.context) scope env size next bound tree
    : Ir.stmt =
  spend ctx;
  match tree with
  | Core.Body term when next < scope.arity ->
      let rest =
        List.init (scope.arity - next) (fun offset ->
            let value = parameter_value scope (next + offset) in
            fun () -> value)
      in
      Ir.Return (lower_spine ctx env term rest)
  | Core.Body term -> tail ctx scope env term
  | Core.Bind rest ->
      if next >= scope.arity then refuse "a case tree binds too many arguments";
      let value = parameter_value scope next in
      lower_tree ctx scope (value :: env) (size + 1) (next + 1)
        (bound @ [ value ]) rest
  | Core.Bound (term, rest) ->
      bind_value ctx (lower ctx env term) (fun value ->
          lower_tree ctx scope (value :: env) (size + 1) next bound rest)
  | Core.Unreachable -> Ir.Unreachable
  | Core.Copattern { record; fields } ->
      let names = record_fields ctx record in
      let values = ref [] and kept = ref [] in
      Iarray.iteri
        (fun field helper ->
          match if field < Array.length names then names.(field) else None with
          | None -> ()
          | Some name ->
              let value =
                if helper = Core.erased then Ir.Erased
                else global ctx helper (List.map (fun v () -> v) bound)
              in
              kept := name :: !kept;
              values := value :: !values)
        fields;
      let names = Array.of_list (List.rev !kept) in
      let values = Array.of_list (List.rev !values) in
      let info = datatype_info ctx record in
      if info.eta then
        Ir.Return
          (Ir.Construct
             (Ir.Record { datatype = record; names }, Array.to_list values))
      else Ir.Return (Ir.Lazy_record (names, values))
  | Core.Split_literal { slot; cases; fallback } -> (
      match scrutinee_local env size slot with
      | Ir.Local scrutinee ->
          let arms =
            Iarray.to_list cases
            |> List.map (fun (value, subtree) ->
                   let value =
                     match literal ctx value with
                     | Ir.Literal value -> value
                     | _ -> refuse "literal pattern"
                   in
                   (value, lower_tree ctx scope env size next bound subtree))
          in
          Ir.Literal_switch
            {
              scrutinee;
              arms;
              default = lower_tree ctx scope env size next bound fallback;
            }
      | _ -> refuse "a literal split on an erased argument")
  | Core.Split { slot; data; branches; _ } -> (
      let present =
        Iarray.to_list branches
        |> List.mapi (fun ordinal branch -> (ordinal, branch))
        |> List.filter_map (fun (ordinal, branch) ->
               Option.map (fun b -> (ordinal, b)) branch)
      in
      match scrutinee_local env size slot with
      | Ir.Erased -> (
          (* Matching an erased value is still an inspection: a datatype
             erased only because nothing inspected it must be kept. *)
          if count_fields present > 0 then
            Hashtbl.replace ctx.inspected (canonical ctx data) ();
          match present with
          | [ (_, (count, subtree)) ] ->
              let rec push count env =
                if count = 0 then env else push (count - 1) (Ir.Erased :: env)
              in
              lower_tree ctx scope (push count env) (size + count) next bound
                subtree
          | [] -> Ir.Unreachable
          | _ ->
              (* Erasing this datatype was wrong for this program: say so,
                 so that the next pass keeps it. *)
              Hashtbl.replace ctx.inspected (canonical ctx data) ();
              refuse "a split on an erased argument with several branches")
      | Ir.Local scrutinee ->
          Hashtbl.replace ctx.inspected (canonical ctx data) ();
          let info = datatype_info ctx data in
          let constructor ordinal =
            if ordinal < Array.length info.constructors then
              info.constructors.(ordinal)
            else refuse "a branch without a constructor"
          in
          let kind =
            if natural_datatype ctx data then Ir.Natural_switch
            else if boolean_datatype ctx data then Ir.Boolean_switch
            else if info.record then Ir.Record_split
            else Ir.Tagged_switch
          in
          let arm (ordinal, (count, subtree)) =
            let id = constructor ordinal in
            let tag, field_names =
              match kind with
              | Ir.Natural_switch ->
                  let suc =
                    match ctx.natural with Some (_, s) -> s | None -> -1
                  in
                  if id = suc then (1, [| Some "pred" |]) else (0, [||])
              | Ir.Boolean_switch ->
                  let true_ =
                    match ctx.boolean with Some (_, t) -> t | None -> -1
                  in
                  ((if id = true_ then 1 else 0), [||])
              | Ir.Record_split -> (0, record_fields ctx data)
              | Ir.Tagged_switch -> (
                  match classify ctx id with
                  | Classification.Constructor_def { mask; _ } ->
                      let next = ref 0 in
                      ( ordinal,
                        Array.map
                          (fun erased ->
                            if erased then None
                            else
                              let field = "f" ^ string_of_int !next in
                              incr next;
                              Some field)
                          mask )
                  | _ -> refuse "a constructor branch")
            in
            if Array.length field_names <> count then
              refuse
                ("a branch of " ^ name ctx id
               ^ " binds an unexpected field count");
            let binds = ref [] in
            let env =
              Array.fold_left
                (fun env field ->
                  match field with
                  | None -> Ir.Erased :: env
                  | Some field ->
                      let local = fresh ctx in
                      binds := (local, field) :: !binds;
                      Ir.Local local :: env)
                env field_names
            in
            {
              Ir.tag;
              binds = List.rev !binds;
              body = lower_tree ctx scope env (size + count) next bound subtree;
            }
          in
          let arms = List.map arm present in
          let complete = List.length present = Array.length info.constructors in
          Ir.Switch
            {
              scrutinee;
              datatype = data;
              kind;
              arms;
              default = (if complete then None else Some Ir.Unreachable);
            }
      | _ -> refuse "a split on a computed value")

let lower_definition (ctx : Classification.context) id : Ir.definition =
  match classify ctx id with
  | Classification.Function_def { arity; mask }
  | Classification.Selector { arity; mask; _ } -> (
      match definition ctx id with
      | _, Core.Function { tree = Some tree; _ } ->
          let parameters = Array.init arity (fun _ -> fresh ctx) in
          let scope = { self = id; arity; mask; parameters; loops = false } in
          let body = lower_tree ctx scope [] 0 0 [] tree in
          {
            id;
            agda_name = name ctx id;
            parameters =
              Array.to_list parameters
              |> List.filteri (fun index _ -> not mask.(index));
            body;
            loops = scope.loops;
          }
      | _ -> refuse (name ctx id ^ " has no clauses to compile"))
  | _ -> refuse (name ctx id ^ " is not a function")

(* {2 Types for declarations} *)
