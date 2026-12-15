include Erase_ir
module Classification = Erase_classify

let lower_definition = Erase_terms.lower_definition

let refuse, name, definition, short_name =
  Classification.(refuse, name, definition, short_name)

let ( spend,
      ends_in_sort,
      natural_datatype,
      boolean_datatype,
      retained_count,
      enqueue ) =
  Classification.
    ( spend,
      ends_in_sort,
      natural_datatype,
      boolean_datatype,
      retained_count,
      enqueue )

let canonical, erasable, pointfree_telescope =
  Classification.(canonical, erasable, pointfree_telescope)

let datatype_info, classify, context =
  Classification.(datatype_info, classify, context)

let trim = String.trim

(* The text between [{-#] and [#-}], split at the first run of blanks. *)
let pragma_words text =
  let inner =
    if
      String.length text >= 6
      && String.starts_with ~prefix:"{-#" text
      && String.ends_with ~suffix:"#-}" text
    then String.sub text 3 (String.length text - 6)
    else text
  in
  let inner = trim inner in
  let split text =
    let length = String.length text in
    let rec stop index =
      if index < length && not (String.contains " \t\r\n" text.[index]) then
        stop (index + 1)
      else index
    in
    let at = stop 0 in
    (String.sub text 0 at, trim (String.sub text at (length - at)))
  in
  let keyword, rest = split inner in
  let backend, rest = split rest in
  (keyword, backend, rest)

let foreign_pragmas ?(backend = "JS") ~module_name ~path source =
  let tokens = Lex.scan_literate ~path source in
  if Lex.has_errors tokens then Error (path ^ ": lexical error in pragmas")
  else
    let bindings = ref [] and blocks = ref [] and failure = ref None in
    for index = 0 to Lex.count tokens - 1 do
      if Lex.kind tokens index = Lex.Pragma then
        match pragma_words (Lex.text tokens index) with
        | "COMPILE", target, rest when String.equal target backend -> (
            (* The name is one word, and may itself contain [=], as in
               [_>>=_]. *)
            let name, after =
              match String.index_from_opt rest 0 ' ' with
              | Some at ->
                  ( String.sub rest 0 at,
                    trim (String.sub rest at (String.length rest - at)) )
              | None -> (rest, "")
            in
            match String.length after with
            | length when length > 1 && after.[0] = '=' ->
                let code = trim (String.sub after 1 (length - 1)) in
                if name = "" || code = "" then
                  failure :=
                    Some (path ^ ": empty COMPILE " ^ backend ^ " pragma")
                else
                  bindings :=
                    { agda_name = module_name ^ "." ^ name; code } :: !bindings
            | _ ->
                failure :=
                  Some
                    (path ^ ": expected {-# COMPILE " ^ backend
                   ^ " name = code #-}"))
        | "FOREIGN", target, code when String.equal target backend ->
            blocks := code :: !blocks
        | _ -> ()
    done;
    match !failure with
    | Some message -> Error message
    | None -> Ok { bindings = List.rev !bindings; blocks = List.rev !blocks }

(* {1 Lowering} *)

let builtin_type (ctx : Classification.context) id =
  if natural_datatype ctx id then Some Ty_natural
  else if boolean_datatype ctx id then Some Ty_boolean
  else
    match definition ctx id with
    | _, Core.Primitive (Core.Text_type Core.String_type) -> Some Ty_string
    | _, Core.Primitive (Core.Text_type Core.Character_type) ->
        Some Ty_character
    | _, Core.Primitive Core.Word_type -> Some Ty_word
    | _ -> (
        match name ctx id with
        | "Agda.Builtin.String.String" -> Some Ty_string
        | "Agda.Builtin.Char.Char" -> Some Ty_character
        | "Agda.Builtin.Word.Word64" -> Some Ty_word
        | "Agda.Builtin.Float.Float" -> Some Ty_float
        | _ -> None)

(* Which datatype parameters are types, the generic parameters of its
   declaration. *)
let generic_parameters ctx data =
  let type_, info =
    match definition ctx data with
    | type_, Core.Datatype info -> (type_, info)
    | _ -> refuse "datatype"
  in
  let rec walk index acc = function
    | Core.Pi (binder, domain, codomain) when index < info.parameters ->
        let generic =
          if ends_in_sort domain then
            Some
              (if binder.Core.name = "" || binder.name = "_" then
                 "T" ^ string_of_int index
               else binder.name)
          else None
        in
        walk (index + 1) (generic :: acc) codomain
    | _ -> List.rev acc
  in
  walk 0 [] type_

let rec ty_of ctx env term =
  let rec spine term args =
    match term with
    | Core.App (fn, argument) -> spine fn (argument :: args)
    | Core.Var index -> (
        match List.nth_opt env index with Some ty -> ty | None -> Ty_unknown)
    | Core.Def id -> (
        match builtin_type ctx id with
        | Some ty -> ty
        | None -> (
            match definition ctx id with
            | _, Core.Datatype _ ->
                let generics = generic_parameters ctx id in
                let args =
                  List.filteri
                    (fun index _ ->
                      match List.nth_opt generics index with
                      | Some (Some _) -> true
                      | _ -> false)
                    args
                  |> List.map (ty_of ctx env)
                in
                Ty_data (id, args)
            | _, Core.Function { tree = Some tree; _ } -> (
                (* Unfold a type alias such as [A × B = Σ A (λ _ → B)]. *)
                spend ctx;
                let rec binds count = function
                  | Core.Bind rest -> binds (count + 1) rest
                  | Core.Body body when count = List.length args -> Some body
                  | _ -> None
                in
                match binds 0 tree with
                | Some body ->
                    ty_of ctx (List.rev_map (ty_of ctx env) args) body
                | None -> Ty_unknown)
            | _ -> Ty_unknown))
    | Core.Lam (_, body) when args = [] -> ty_of ctx (Ty_unknown :: env) body
    | Core.Pi (binder, domain, codomain) when args = [] ->
        let argument =
          if erasable ctx binder domain then Ty_unknown
          else ty_of ctx env domain
        in
        Ty_closure (argument, ty_of ctx (Ty_unknown :: env) codomain)
    | _ -> Ty_unknown
  in
  match spine term [] with
  | ty -> ty
  | exception Classification.Refuse _ -> Ty_unknown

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
      | Core.Pi (binder, domain, codomain) ->
          if mask.(index) then
            let ty =
              if ends_in_sort domain then
                Ty_variable (generic_name used binder.Core.name)
              else Ty_unknown
            in
            walk (index + 1) (ty :: env) params codomain
          else
            walk (index + 1) (Ty_unknown :: env)
              (ty_of ctx env domain :: params)
              codomain
      | _ ->
          (* Arguments the telescope does not show, such as those of a type
             alias, are kept and unknown. *)
          let rest =
            List.init (arity - index) (fun offset ->
                if mask.(index + offset) then None else Some Ty_unknown)
            |> List.filter_map Fun.id
          in
          (List.rev_append params rest, Ty_unknown)
  in
  let params, result = walk 0 [] [] type_ in
  let generic = List.rev !used in
  if retained_count mask = 0 then (result, generic)
  else (Ty_function (params, result), generic)

let datatype_declaration ctx data =
  let info = datatype_info ctx data in
  let generics = generic_parameters ctx data in
  let names = List.filter_map Fun.id generics in
  let constructors =
    Array.to_list info.constructors
    |> List.filter_map (fun id ->
           match (classify ctx id, definition ctx id) with
           | ( Classification.Constructor_def { arity; mask; shape },
               (type_, Core.Constructor c) ) ->
               let rec params index env type_ =
                 match type_ with
                 | Core.Pi (_, _, codomain) when index < c.parameters ->
                     let ty =
                       match List.nth_opt generics index with
                       | Some (Some name) -> Ty_variable name
                       | _ -> Ty_unknown
                     in
                     params (index + 1) (ty :: env) codomain
                 | _ -> (env, type_)
               in
               let env, fields = params 0 [] type_ in
               let rec field index env acc type_ =
                 if index = arity then List.rev acc
                 else
                   match type_ with
                   | Core.Pi (_, domain, codomain) ->
                       let acc =
                         if mask.(index) then acc
                         else ty_of ctx env domain :: acc
                       in
                       field (index + 1) (Ty_unknown :: env) acc codomain
                   | _ -> List.rev acc
               in
               Some (short_name (name ctx id), shape, field 0 env [] fields)
           | _ -> None
           | exception Classification.Refuse _ -> None)
  in
  { data_id = data; data_name = name ctx data; generics = names; constructors }

let rec referenced acc = function
  | Ty_data (id, args) -> List.fold_left referenced (id :: acc) args
  | Ty_function (params, result) ->
      List.fold_left referenced (referenced acc result) params
  | Ty_closure (a, b) -> referenced (referenced acc a) b
  | _ -> acc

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
            declaration.constructors
      | exception Classification.Refuse _ -> ())
  in
  List.iter (fun export -> List.iter visit (referenced [] export.ty)) exports;
  List.sort (fun a b -> compare a.data_id b.data_id) !found

(* {2 Programs} *)

(* The elaborator names a with-function [f-with-n]. *)
let generated name =
  match String.rindex_opt name '-' with
  | Some at when at >= 5 && at + 1 < String.length name ->
      String.sub name (at - 5) 5 = "-with"
      && String.for_all
           (function '0' .. '9' -> true | _ -> false)
           (String.sub name (at + 1) (String.length name - at - 1))
  | _ -> false

let top_level ~module_name full =
  let prefix = module_name ^ "." in
  String.starts_with ~prefix full
  &&
  let rest =
    String.sub full (String.length prefix)
      (String.length full - String.length prefix)
  in
  rest <> "" && (not (String.contains rest '.')) && not (generated rest)

let top_level_names checked ~module_name =
  let prefix = String.length module_name + 1 in
  List.init
    (Check.Hir.global_count checked - Check.Hir.first_definition)
    (fun index ->
      Check.Hir.global_name checked (index + Check.Hir.first_definition))
  |> List.filter (top_level ~module_name)
  |> List.map (fun full -> String.sub full prefix (String.length full - prefix))
  |> List.sort_uniq String.compare

let closed_value checked term =
  let ctx = context checked no_foreign in
  match Erase_terms.lower ctx [] term with
  | value ->
      if ctx.queue = [] then Ok value else Error "the value calls a definition"
  | exception Classification.Refuse message -> Error message

let rec unknown_in = function
  | Ty_unknown -> true
  | Ty_data (_, args) -> List.exists unknown_in args
  | Ty_function (params, result) -> List.exists unknown_in (result :: params)
  | Ty_closure (a, b) -> unknown_in a || unknown_in b
  | Ty_natural | Ty_boolean | Ty_string | Ty_character | Ty_float | Ty_word
  | Ty_variable _ ->
      false

let lower_once ?roots ~foreign (ctx : Classification.context) checked
    ~module_name =
  try
    if Check.Hir.rewriting_active checked then
      refuse "the module has active rewrite rules";
    List.iter
      (fun ({ agda_name; _ } : binding) ->
        let found = ref false in
        for id = 0 to Check.Hir.global_count checked - 1 do
          if String.equal (name ctx id) agda_name then
            match definition ctx id with
            | _, Core.Axiom -> found := true
            | _ ->
                refuse ("COMPILE JS may bind only a postulate, not " ^ agda_name)
        done;
        if not !found then refuse ("COMPILE JS names no postulate " ^ agda_name))
      foreign.bindings;
    let candidates =
      List.init
        (Check.Hir.global_count checked - Check.Hir.first_definition)
        (fun index -> index + Check.Hir.first_definition)
      |> List.filter (fun id -> top_level ~module_name (name ctx id))
    in
    let selected =
      match roots with
      | None -> candidates
      | Some roots ->
          List.map
            (fun root ->
              let full = module_name ^ "." ^ root in
              match
                List.find_opt
                  (fun id -> String.equal (name ctx id) full)
                  candidates
              with
              | Some id -> id
              | None -> refuse ("no top-level definition named " ^ root))
            roots
    in
    let exports =
      List.filter_map
        (fun id ->
          match classify ctx id with
          (* A function whose arguments are all erased runs when the
             module is imported, so one that only refutes an absurd
             argument, such as [⊥-elim], is not exported. *)
          | Classification.Function_def { arity; mask }
          | Classification.Selector { arity; mask; _ }
            when arity > 0 && retained_count mask = 0 ->
              None
          | Classification.Function_def { arity; mask }
          | Classification.Selector { arity; mask; _ } ->
              enqueue ctx id;
              let type_, declared = definition ctx id in
              let type_ =
                match declared with
                | Core.Function { tree = Some tree; _ } ->
                    pointfree_telescope ctx type_ tree
                | _ -> type_
              in
              let ty, generic = export_type ctx ~arity ~mask type_ in
              Some { name = short_name (name ctx id); target = id; ty; generic }
          | _ -> None)
        selected
    in
    let lowered = Hashtbl.create 64 in
    let rec drain () =
      match ctx.queue with
      | [] -> ()
      | id :: rest ->
          ctx.queue <- rest;
          if not (Hashtbl.mem lowered id) then
            Hashtbl.replace lowered id (lower_definition ctx id);
          drain ()
    in
    drain ();
    let definitions =
      Hashtbl.fold (fun _ definition acc -> definition :: acc) lowered []
      |> List.sort (fun a b -> compare a.id b.id)
    in
    Ok
      {
        definitions;
        exports;
        datatypes = collect_datatypes ctx exports;
        blocks = foreign.blocks;
        trusted = List.sort String.compare ctx.trusted;
      }
  with
  | Classification.Refuse message -> Error message
  | Core.Resource_exhausted _ ->
      Error "the checker's budget ran out while lowering"

(* A whole program can erase the values of a datatype it never inspects:
   no split and no projection reads one, so no result depends on which value
   it is. Start by erasing every datatype except those an export's type names,
   whose values JavaScript reads, lower, and keep each erased datatype that the
   lowered code inspects after all; repeat until nothing changes. Proofs that
   only inspect each other, such as the cases of [≤-trans], vanish together.
   A program with foreign bindings keeps everything, since foreign code may
   inspect any value. Values of a datatype in Prop are always erased. *)
let lower ?roots ?(foreign = no_foreign) checked ~module_name =
  let first = context checked foreign in
  match lower_once ?roots ~foreign first checked ~module_name with
  | Error _ as error -> error
  | Ok program when program.trusted <> [] -> Ok program
  (* JavaScript may read any value an export returns or takes. When an
     export's type is not fully known, as for a component behind a type
     alias, its datatypes cannot be listed, so nothing more is erased. *)
  | Ok program
    when List.exists
           (fun (export : export) -> unknown_in export.ty)
           program.exports ->
      Ok program
  | Ok program ->
      let exported = Hashtbl.create 16 in
      List.iter
        (fun data -> Hashtbl.replace exported (canonical first data.data_id) ())
        program.datatypes;
      let erased = Hashtbl.create 64 in
      for
        id = Check.Hir.first_definition to Check.Hir.global_count checked - 1
      do
        match Check.Hir.compiled_definition checked id with
        | _, Core.Datatype info
          when info.defined && not (Hashtbl.mem exported (canonical first id))
          ->
            Hashtbl.replace erased (canonical first id) ()
        | _ -> ()
      done;
      let rec iterate rounds =
        let ctx = context checked foreign in
        Hashtbl.iter (fun id () -> Hashtbl.replace ctx.uninspected id ()) erased;
        let result = lower_once ?roots ~foreign ctx checked ~module_name in
        let kept =
          Hashtbl.fold
            (fun id () acc ->
              if Hashtbl.mem ctx.inspected id then id :: acc else acc)
            erased []
        in
        match kept with
        | [] -> result
        | _ when rounds = 0 -> Ok program
        | _ ->
            List.iter (Hashtbl.remove erased) kept;
            iterate (rounds - 1)
      in
      (* A pass differs from the first only where it looks up a datatype it
         erases. When the first pass looked up none of them, every later
         pass repeats it, so its program is the result. *)
      let consulted id () found = found || Hashtbl.mem first.consulted id in
      if Hashtbl.fold consulted erased false then iterate 64 else Ok program
