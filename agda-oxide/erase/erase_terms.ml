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

let literal (literal : Term.literal) : Ir.literal =
  match literal with
  | Nat n -> Natural (string_of_int n)
  | Wide_nat n -> Natural (Natural.to_string n)
  | Text (bytes, start) -> Text (Term.text_contents bytes start)
  | Character scalar -> Character scalar
  | Word { high; low } -> Word (Term.word_text ~high ~low)
  | Float x -> Float x
  | Name _ | Metavariable _ ->
      refuse "reflected names and metavariables are not compiled"

let atomic (expression : Ir.expr) =
  match expression with
  | Ir.Local _ | Ir.Erased | Ir.Literal _ | Ir.Constant _ | Ir.Foreign _ -> true
  | _ -> false

let rec lookup env index =
  match env with
  | value :: rest -> if index = 0 then value else lookup rest (index - 1)
  | [] -> refuse "a variable outside its scope"

(* The record that a projection of type [type_] takes apart. *)
let rec projected_record = function
  | Term.Pi (binder, domain, _) when binder.visibility = Term.Explicit ->
      Classification.type_head domain
  | Term.Pi (_, _, codomain) -> projected_record codomain
  | _ -> None

(* The code matches on or projects from [data], so a later pass must not
   erase it. *)
let inspect (ctx : Classification.context) data =
  Hashtbl.replace ctx.inspected (canonical ctx data) ()

let field_name names field =
  if field < Array.length names then names.(field) else None

let rec lower (ctx : Classification.context) env term : Ir.expr =
  lower_spine ctx env term []

and lower_spine ctx env term args =
  spend ctx;
  match term with
  | Term.App (fn, argument) ->
      lower_spine ctx env fn ((fun () -> lower ctx env argument) :: args)
  | Term.Var index -> apply_rest (lookup env index) args
  | Term.Lam (_, body) -> (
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
  | Term.Def id -> global ctx id args
  | Term.Con id -> global ctx id args
  | Term.Meta meta -> (
      match Check.Hir.meta_term ctx.checked meta with
      | Some solution -> lower_spine ctx [] solution args
      | None -> refuse "an unsolved metavariable")
  | Term.Lit value -> apply_rest (Ir.Literal (literal value)) args
  | Term.Pi _ | Term.Sort _ -> Ir.Erased
  | Term.Proj (record, field, projection) ->
      let value = lower ctx env record in
      apply_rest (project ctx value field projection) args

and project ctx value field projection =
  let type_, _ = definition ctx projection in
  match (value, projected_record type_) with
  | Ir.Erased, data ->
      (* Projecting an erased record is an inspection too. *)
      Option.iter (inspect ctx) data;
      Ir.Erased
  | _, None -> refuse "projection without a record type"
  | _, Some data -> (
      inspect ctx data;
      let names = record_fields ctx data in
      match field_name names field with
      | Some name ->
          (* The position counts only the retained fields before it. *)
          let earlier = Array.sub names 0 field in
          let position = Array.length (Classification.retained earlier) in
          Ir.Field (value, position, name)
      | None -> Ir.Erased)

and global ctx id args =
  match (classify ctx id : Classification.classification) with
  | Type_like | Erased_def -> Ir.Erased
  | Foreign_def code -> apply_rest (Ir.Foreign code) args
  | Selector { arity; scrutinee; on_false; on_true; _ }
    when List.length args >= arity ->
      let nth index = (List.nth args index) () in
      let condition = nth scrutinee in
      let written : Ir.written =
        { condition = scrutinee; if_true = on_true; if_false = on_false }
      in
      let chosen = Ir.If (condition, nth on_true, nth on_false, written) in
      apply_rest chosen (List.filteri (fun index _ -> index >= arity) args)
  | Selector { arity; mask; _ } | Function_def { arity; mask } ->
      enqueue ctx id;
      if retained_count mask = 0 then
        saturate ctx ~arity ~mask args (fun _ -> Ir.Constant id)
      else saturate ctx ~arity ~mask args (fun kept -> Ir.Call (id, kept))
  | Builtin_op { arity; mask; op } ->
      saturate ctx ~arity ~mask args (fun kept -> Ir.Primitive (op, kept))
  | Constructor_def { arity; mask; shape } ->
      saturate ctx ~arity ~mask args (fun kept -> Ir.Construct (shape, kept))
  | Proof { arity; refl } ->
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
    | Term.App (fn, argument) -> spine fn (argument :: args)
    | Term.Def id when id = scope.self && List.length args = scope.arity ->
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

(* What a point of a case tree has bound. *)
type bindings = {
  env : Ir.expr list;  (** The scope, from the newest variable. *)
  size : int;  (** Its length. *)
  taken : int;  (** The parameters bound so far. *)
  arguments : Ir.expr list;  (** Their values in order. *)
}

let bind value bound =
  { bound with env = value :: bound.env; size = bound.size + 1 }

let rec bind_erased count bound =
  if count = 0 then bound else bind_erased (count - 1) (bind Ir.Erased bound)

let scrutinee_local { env; size; _ } slot =
  if slot < 0 || slot >= size then
    refuse "a split outside the case tree's scope";
  lookup env (size - 1 - slot)

let switch_kind (ctx : Classification.context) data (info : Term.datatype) :
    Ir.switch_kind =
  if natural_datatype ctx data then Natural_switch
  else if boolean_datatype ctx data then Boolean_switch
  else if info.record then Record_split
  else Tagged_switch

(* The names of a constructor's fields in the order of [mask], none for an
   erased one. *)
let numbered_fields mask =
  let next = ref 0 in
  Array.map
    (fun erased ->
      if erased then None
      else
        let field = "f" ^ string_of_int !next in
        incr next;
        Some field)
    mask

(* The tag that selects a constructor's branch and the fields it binds. *)
let branch_shape (ctx : Classification.context) ~data ~ordinal id
    (kind : Ir.switch_kind) =
  let is_second constructors =
    match constructors with Some (_, second) -> id = second | None -> false
  in
  match kind with
  | Natural_switch ->
      if is_second ctx.natural then (1, [| Some "pred" |]) else (0, [||])
  | Boolean_switch -> ((if is_second ctx.boolean then 1 else 0), [||])
  | Record_split -> (0, record_fields ctx data)
  | Tagged_switch -> (
      match classify ctx id with
      | Classification.Constructor_def { mask; _ } ->
          (ordinal, numbered_fields mask)
      | _ -> refuse "a constructor branch")

(* Bind the fields of a branch, with fresh locals for the retained ones. *)
let bind_fields ctx fields bound =
  let bound, binds =
    Array.fold_left
      (fun (bound, binds) field ->
        match field with
        | None -> (bind Ir.Erased bound, binds)
        | Some field ->
            let local = fresh ctx in
            (bind (Ir.Local local) bound, (local, field) :: binds))
      (bound, []) fields
  in
  (bound, List.rev binds)

(* The branches that are present, with their constructor ordinals. *)
let present_branches branches =
  Iarray.to_list branches
  |> List.mapi (fun ordinal branch ->
         Option.map (fun (count, subtree) -> (ordinal, count, subtree)) branch)
  |> List.filter_map Fun.id

let rec lower_tree (ctx : Classification.context) scope bound tree : Ir.stmt =
  spend ctx;
  match tree with
  | Term.Body term when bound.taken < scope.arity ->
      let missing =
        List.init (scope.arity - bound.taken) (fun offset ->
            let value = parameter_value scope (bound.taken + offset) in
            fun () -> value)
      in
      Ir.Return (lower_spine ctx bound.env term missing)
  | Term.Body term -> tail ctx scope bound.env term
  | Term.Bind rest ->
      if bound.taken >= scope.arity then
        refuse "a case tree binds too many arguments";
      let value = parameter_value scope bound.taken in
      let bound = bind value bound in
      lower_tree ctx scope
        {
          bound with
          taken = bound.taken + 1;
          arguments = bound.arguments @ [ value ];
        }
        rest
  | Term.Bound (term, rest) ->
      bind_value ctx (lower ctx bound.env term) (fun value ->
          lower_tree ctx scope (bind value bound) rest)
  | Term.Unreachable -> Ir.Unreachable
  | Term.Copattern { record; fields } ->
      Ir.Return (copattern ctx bound record fields)
  | Term.Split_literal { slot; cases; fallback } -> (
      match scrutinee_local bound slot with
      | Ir.Local scrutinee ->
          let arms =
            Iarray.to_list cases
            |> List.map (fun (value, subtree) ->
                   let value = literal value in
                   (value, lower_tree ctx scope bound subtree))
          in
          let default = lower_tree ctx scope bound fallback in
          Ir.Literal_switch { scrutinee; arms; default }
      | _ -> refuse "a literal split on an erased argument")
  | Term.Split { slot; data; branches; _ } -> (
      let present = present_branches branches in
      match scrutinee_local bound slot with
      | Ir.Erased -> erased_split ctx scope bound data present
      | Ir.Local scrutinee -> split ctx scope bound ~scrutinee data present
      | _ -> refuse "a split on a computed value")

(* A record defined field by field. Each helper takes the arguments bound so
   far. *)
and copattern ctx bound record fields : Ir.expr =
  let names = record_fields ctx record in
  let kept = ref [] in
  Iarray.iteri
    (fun field helper ->
      match field_name names field with
      | None -> ()
      | Some name ->
          let value =
            if helper = Term.erased then Ir.Erased
            else global ctx helper (List.map (fun v () -> v) bound.arguments)
          in
          kept := (name, value) :: !kept)
    fields;
  let names, values = List.split (List.rev !kept) in
  let names = Array.of_list names in
  if (datatype_info ctx record).eta then
    Construct (Record { datatype = record; names }, values)
  else Lazy_record (names, Array.of_list values)

(* Matching an erased value is still an inspection: a datatype erased only
   because nothing inspected it must be kept. *)
and erased_split ctx scope bound data present =
  if List.exists (fun (_, count, _) -> count > 0) present then inspect ctx data;
  match present with
  | [] -> Ir.Unreachable
  | [ (_, count, subtree) ] ->
      lower_tree ctx scope (bind_erased count bound) subtree
  | _ ->
      (* Erasing this datatype was wrong for this program: say so,
         so that the next pass keeps it. *)
      inspect ctx data;
      refuse "a split on an erased argument with several branches"

and split ctx scope bound ~scrutinee data present =
  inspect ctx data;
  let ({ Term.constructors; _ } as info) = datatype_info ctx data in
  let kind = switch_kind ctx data info in
  let arm (ordinal, count, subtree) =
    if ordinal >= Array.length constructors then
      refuse "a branch without a constructor";
    let id = constructors.(ordinal) in
    let tag, fields = branch_shape ctx ~data ~ordinal id kind in
    if Array.length fields <> count then
      refuse ("a branch of " ^ name ctx id ^ " binds an unexpected field count");
    let bound, binds = bind_fields ctx fields bound in
    { Ir.tag; binds; body = lower_tree ctx scope bound subtree }
  in
  let arms = List.map arm present in
  let complete = List.length present = Array.length constructors in
  let default = if complete then None else Some Ir.Unreachable in
  Ir.Switch { scrutinee; datatype = data; kind; arms; default }

let lower_definition (ctx : Classification.context) id : Ir.definition =
  match classify ctx id with
  | Classification.Function_def { arity; mask }
  | Classification.Selector { arity; mask; _ } -> (
      match definition ctx id with
      | _, Term.Function { tree = Some tree; _ } ->
          let parameters = Array.init arity (fun _ -> fresh ctx) in
          let scope = { self = id; arity; mask; parameters; loops = false } in
          let bound = { env = []; size = 0; taken = 0; arguments = [] } in
          let body = lower_tree ctx scope bound tree in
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
