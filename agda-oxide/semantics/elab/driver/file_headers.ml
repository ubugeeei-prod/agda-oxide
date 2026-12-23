let source_diagnostic path tokens token message =
  let position = Lex.token tokens token in
  {
    Session.path;
    source = Lex.source tokens;
    start = position.#start;
    length = position.#length;
    line = position.#line;
    column = position.#column;
    message;
  }

let source_error path tokens token message =
  Session.Error (source_diagnostic path tokens token message)

(* Name the module that ran out, at the last position its check recorded,
   rather than an importer. *)
let locate_exhaustion (session : Session.session) ~path tokens check =
  try check ()
  with Term.Resource_exhausted resource ->
    let origin = Term.origin session.Session.core in
    let token =
      if origin >= 0 && origin < Lex.count tokens then origin else 0
    in
    raise
      (Elab_session.Module_exhausted
         (resource, source_diagnostic path tokens token ""))

let written_module_name file =
  match Parse.header file with
  | Some ({ form = Parse.Underscore; _ }, _) | None -> None
  | Some (name, _) -> Some name

let inferred_module_name path =
  let file = Filename.basename path in
  match Lex.source_suffix file with
  | Some suffix -> Filename.chop_suffix file suffix
  | None -> Filename.remove_extension file

let root_name ~path file =
  match written_module_name file with
  | Some name -> Parse.name_text (Parse.tokens file) name
  | None -> inferred_module_name path

let check_inferred_module_name path tokens name =
  (* A file contributes one module name component. Read it with the same
     lexer that reads components in a written module header. *)
  let spelling = Lex.scan (Source.of_string name) in
  let rec first_name index =
    let kind = Lex.kind spelling index in
    if Lex.is_trivia kind then first_name (index + 1) else kind = Lex.Name
  in
  if
    Lex.has_errors spelling
    || Lex.significant_count spelling <> 1
    || not (first_name 0)
  then
    raise
      (source_error path tokens 0
         "the file name cannot be used as an inferred module name")

(* An OPTIONS pragma before the header sets only the root's own options. Its
   imports are checked with their own options, and importing one compares
   them with the root's at the import itself. *)
let options_pragma tokens ({ decl; token } : Parse.declaration) =
  match decl with
  | Parse.Pragma -> (
      match Pragmas.pragma_words (Lex.text tokens token) with
      | "{-#" :: "OPTIONS" :: _ -> true
      | _ -> false)
  | _ -> false

(* Selecting a name for export does not use it as a term. The interface
   still carries usage warnings to downstream clients. Module arguments,
   parameters and even a single other declaration can contain a use. *)
let imports_only file =
  match Parse.header file with
  | Some (_, []) ->
      List.for_all
        (fun (declaration : Parse.declaration) ->
          match declaration.decl with
          | Import { arguments = []; _ } -> true
          | _ -> false)
        (Parse.declarations file)
      && List.for_all (options_pragma (Parse.tokens file)) (Parse.preamble file)
  | _ -> false
