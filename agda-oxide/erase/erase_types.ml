module Ir = Erase_ir
module Context = Erase_context
module Relevance = Erase_relevance
module Classification = Erase_classify

let refuse, spend, name, definition = Context.(refuse, spend, name, definition)
let short_name = Context.short_name

let ends_in_sort, erasable, retained_count =
  Relevance.(ends_in_sort, erasable, retained_count)

(* {1 Types for declarations}

   What a host sees of a definition's checked type. *)

let builtin_type (ctx : Context.context) id =
  if Context.natural_datatype ctx id then Some Ir.Ty_natural
  else if Context.boolean_datatype ctx id then Some Ir.Ty_boolean
  else
    match definition ctx id with
    | _, Term.Primitive (Term.Text_type Term.String_type) -> Some Ir.Ty_string
    | _, Term.Primitive (Term.Text_type Term.Character_type) ->
        Some Ir.Ty_character
    | _, Term.Primitive Term.Word_type -> Some Ir.Ty_word
    | _ -> (
        match name ctx id with
        | "Agda.Builtin.String.String" -> Some Ir.Ty_string
        | "Agda.Builtin.Char.Char" -> Some Ir.Ty_character
        | "Agda.Builtin.Word.Word64" -> Some Ir.Ty_word
        | "Agda.Builtin.Float.Float" -> Some Ir.Ty_float
        | _ -> None)

(* Which datatype parameters are types, the generic parameters of its
   declaration. *)
let generic_parameters ctx data =
  let type_, info =
    match definition ctx data with
    | type_, Term.Datatype info -> (type_, info)
    | _ -> refuse "datatype"
  in
  let rec walk index acc = function
    | Term.Pi (binder, domain, codomain) when index < info.parameters ->
        let generic =
          if ends_in_sort domain then
            Some
              (if binder.name = "" || binder.name = "_" then
                 "T" ^ string_of_int index
               else binder.name)
          else None
        in
        walk (index + 1) (generic :: acc) codomain
    | _ -> List.rev acc
  in
  walk 0 [] type_

(* The body of a type alias that binds [arity] arguments and does nothing
   else. *)
let rec alias_body ~arity = function
  | Term.Bind rest -> alias_body ~arity:(arity - 1) rest
  | Term.Body body when arity = 0 -> Some body
  | _ -> None

(* The declaration type of a term over [env], the types of its variables. A
   part that cannot be described is unknown. *)
let rec ty_of ctx env term =
  let rec spine term args =
    match term with
    | Term.App (fn, argument) -> spine fn (argument :: args)
    | Term.Var index ->
        Option.value (List.nth_opt env index) ~default:Ir.Ty_unknown
    | Term.Def id -> applied ctx env id args
    | Term.Lam (_, body) when args = [] -> ty_of ctx (Ir.Ty_unknown :: env) body
    | Term.Pi (binder, domain, codomain) when args = [] ->
        let argument =
          if erasable ctx binder domain then Ir.Ty_unknown
          else ty_of ctx env domain
        in
        Ir.Ty_closure (argument, ty_of ctx (Ir.Ty_unknown :: env) codomain)
    | _ -> Ir.Ty_unknown
  in
  match spine term [] with
  | ty -> ty
  | exception Context.Refuse _ -> Ir.Ty_unknown

(* The type that definition [id] gives over [args]. *)
and applied ctx env id args =
  match builtin_type ctx id with
  | Some ty -> ty
  | None -> (
      match definition ctx id with
      | _, Term.Datatype _ ->
          let generics = generic_parameters ctx id in
          let is_generic index _ =
            Option.is_some (Option.join (List.nth_opt generics index))
          in
          Ir.Ty_data
            (id, List.filteri is_generic args |> List.map (ty_of ctx env))
      | _, Term.Function { tree = Some tree; _ } -> (
          (* Unfold a type alias such as [A × B = Σ A (λ _ → B)]. *)
          spend ctx;
          match alias_body ~arity:(List.length args) tree with
          | Some body -> ty_of ctx (List.rev_map (ty_of ctx env) args) body
          | None -> Ir.Ty_unknown)
      | _ -> Ir.Ty_unknown)

(* A type variable for a binder, unlike those already [used]. *)
let generic_name used name =
  let base =
    if name = "" || name = "_" then "T"
    else
      String.map
        (fun c ->
          match c with
          | 'A' .. 'Z' | 'a' .. 'z' | '0' .. '9' | '_' -> c
          | _ -> '_')
        name
  in
  let base = match base.[0] with '0' .. '9' -> "T" ^ base | _ -> base in
  let rec pick n =
    let candidate = if n = 0 then base else base ^ string_of_int n in
    if List.mem candidate !used then pick (n + 1)
    else (
      used := candidate :: !used;
      candidate)
  in
  pick 0

(* The declaration type of a function over its first [arity] binders. *)
let export_type ctx ~arity ~mask type_ =
  let used = ref [] in
  let rec walk index env params type_ =
    if index = arity then
      let result = ty_of ctx env type_ in
      (List.rev params, result)
    else
      match type_ with
      | Term.Pi (binder, domain, codomain) ->
          if mask.(index) then
            let ty =
              if ends_in_sort domain then
                Ir.Ty_variable (generic_name used binder.name)
              else Ir.Ty_unknown
            in
            walk (index + 1) (ty :: env) params codomain
          else
            walk (index + 1) (Ir.Ty_unknown :: env)
              (ty_of ctx env domain :: params)
              codomain
      | _ ->
          (* Arguments the telescope does not show, such as those of a type
             alias, are kept and unknown. *)
          let rest =
            List.init (arity - index) (fun offset ->
                if mask.(index + offset) then None else Some Ir.Ty_unknown)
            |> List.filter_map Fun.id
          in
          (List.rev_append params rest, Ir.Ty_unknown)
  in
  let params, result = walk 0 [] [] type_ in
  let generic = List.rev !used in
  if retained_count mask = 0 then (result, generic)
  else (Ir.Ty_function (params, result), generic)

(* The types of a constructor's retained fields over the generic parameters of
   its datatype. *)
let constructor_fields ctx ~generics ~parameters ~arity ~mask type_ =
  let rec fields index env acc type_ =
    match type_ with
    | Term.Pi (_, domain, codomain) when index < arity ->
        let acc = if mask.(index) then acc else ty_of ctx env domain :: acc in
        fields (index + 1) (Ir.Ty_unknown :: env) acc codomain
    | _ -> List.rev acc
  in
  let rec after_parameters index env type_ =
    match type_ with
    | Term.Pi (_, _, codomain) when index < parameters ->
        let ty =
          match List.nth_opt generics index with
          | Some (Some name) -> Ir.Ty_variable name
          | _ -> Ir.Ty_unknown
        in
        after_parameters (index + 1) (ty :: env) codomain
    | _ -> fields 0 env [] type_
  in
  after_parameters 0 [] type_

let datatype_declaration ctx data =
  let info = Context.datatype_info ctx data in
  let generics = generic_parameters ctx data in
  let constructor id =
    match (Classification.classify ctx id, definition ctx id) with
    | ( Context.Constructor_def { arity; mask; shape },
        (type_, Term.Constructor { parameters; _ }) ) ->
        let fields =
          constructor_fields ctx ~generics ~parameters ~arity ~mask type_
        in
        Some (short_name (name ctx id), shape, fields)
    | _ -> None
    | exception Context.Refuse _ -> None
  in
  {
    Ir.data_id = data;
    data_name = name ctx data;
    generics = List.filter_map Fun.id generics;
    constructors = List.filter_map constructor (Array.to_list info.constructors);
  }

(* The datatypes that a type names, onto [acc]. *)
let rec referenced acc = function
  | Ir.Ty_data (id, args) -> List.fold_left referenced (id :: acc) args
  | Ir.Ty_function (params, result) ->
      List.fold_left referenced (referenced acc result) params
  | Ir.Ty_closure (a, b) -> referenced (referenced acc a) b
  | _ -> acc

(* The datatypes that the exports' types name, with those that their
   constructors name in turn. *)
let collect_datatypes ctx exports =
  let seen = Hashtbl.create 16 in
  let found = ref [] in
  let rec visit id =
    if not (Hashtbl.mem seen id) then (
      Hashtbl.replace seen id ();
      match datatype_declaration ctx id with
      | declaration ->
          found := declaration :: !found;
          List.iter
            (fun (_, _, fields) ->
              List.iter (fun ty -> List.iter visit (referenced [] ty)) fields)
            declaration.Ir.constructors
      | exception Context.Refuse _ -> ())
  in
  List.iter (fun export -> List.iter visit (referenced [] export.Ir.ty)) exports;
  List.sort (fun a b -> compare a.Ir.data_id b.Ir.data_id) !found

(* Whether part of a type is not described. *)
let rec unknown_in = function
  | Ir.Ty_unknown -> true
  | Ir.Ty_data (_, args) -> List.exists unknown_in args
  | Ir.Ty_function (params, result) -> List.exists unknown_in (result :: params)
  | Ir.Ty_closure (a, b) -> unknown_in a || unknown_in b
  | Ir.Ty_natural | Ir.Ty_boolean | Ir.Ty_string | Ir.Ty_character | Ir.Ty_float
  | Ir.Ty_word | Ir.Ty_variable _ ->
      false
