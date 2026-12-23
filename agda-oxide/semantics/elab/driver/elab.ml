include Elab_modules

let rec after_options tokens = function
  | declaration :: rest when options_pragma tokens declaration ->
      after_options tokens rest
  | rest -> rest

(* The first declaration after the leading OPTIONS pragmas, if the session
   holds only imports when it is reached. An import written before the header
   comes before the module's parameters. One in the body comes after them, so
   the module must have none. *)
let leading_import file =
  let tokens = Parse.tokens file in
  let first =
    match (after_options tokens (Parse.preamble file), Parse.header file) with
    | declaration :: _, Some _ -> Some declaration
    | [], Some (_, []) -> List.nth_opt (Parse.declarations file) 0
    | _ -> None
  in
  match first with
  | Some { decl = Parse.Import { name; arguments = []; _ }; _ } ->
      let name = Parse.name_text tokens name in
      if String.equal name "Agda.Primitive" then None else Some name
  | _ -> None

(* The imports that an editor recheck can restore at once: the run of
   imports without module arguments that follows the OPTIONS pragmas at the
   start of the file, before any other declaration. The run continues from
   the preamble into the body of a module without parameters, whose header
   binds nothing, and a file without a header begins with its body. Each
   import of the run is observed in order, and after the last one the
   session holds only checked imports and what the root itself did up to
   there, which its first [tokens] tokens determine: they end with the last
   import's last significant token. *)
type import_prefix = { imports : string list; tokens : int }

let import_prefix file =
  let tokens = Parse.tokens file in
  (* The leading imports and the declaration after them, if any. *)
  let rec imports names = function
    | [] -> (List.rev names, None)
    | ({ decl = Parse.Import { name; arguments = []; _ }; _ } :
        Parse.declaration)
      :: rest ->
        imports (Parse.name_text tokens name :: names) rest
    | declaration :: _ -> (List.rev names, Some declaration)
  in
  let names, next =
    match Parse.header file with
    | None -> imports [] (after_options tokens (Parse.declarations file))
    | Some (_, parameters) -> (
        match
          (imports [] (after_options tokens (Parse.preamble file)), parameters)
        with
        | (before, None), [] ->
            let after, next = imports [] (Parse.declarations file) in
            (before @ after, next)
        | (before, None), _ :: _ -> (
            match Parse.declarations file with
            | [] -> (before, None)
            | next :: _ -> (before, Some next))
        | prefix, _ -> prefix)
  in
  (* Up to the last significant token before the next declaration. *)
  let limit =
    match next with Some { token; _ } -> token | None -> Lex.count tokens
  in
  let rec last token =
    if token < 0 then 0
    else if Lex.is_trivia (Lex.kind tokens token) then last (token - 1)
    else token + 1
  in
  match names with
  | [] -> { imports = []; tokens = 0 }
  | _ :: _ -> { imports = names; tokens = last (limit - 1) }

(* The module A.B.C belongs in a file with stem A/B/C. Standard input
   and in-memory documents have no source suffix to match. *)
let matches_file_name ~path name =
  let rec matches path = function
    | [] -> true
    | component :: rest ->
        String.equal (Filename.basename path) component
        && matches (Filename.dirname path) rest
  in
  match Lex.source_suffix path with
  | None -> true
  | Some suffix ->
      matches
        (Filename.chop_suffix path suffix)
        (List.rev (String.split_on_char '.' name))

(* The root's options stay in force in its session after its check. *)
let checked_root (session : session) name interface =
  Hashtbl.replace session.Session.modules name (Session.Checked interface);
  session.core.level_universe <- Options.level_universe interface.options;
  session.core.omega_in_omega <- Options.omega_in_omega interface.options;
  session.core.max_inversion_depth <-
    Options.inversion_max_depth interface.options;
  interface.warnings

let check ?boundary session ~load ?solve ?interact ?observe ?navigation
    ?(library = No_library) ~path (file : Parse.t) =
  let tokens = Parse.tokens file in
  let name = root_name ~path file in
  session.Session.debug_trace <- ([], 0);
  (match written_module_name file with
  | Some header when not (matches_file_name ~path name) ->
      raise
        (source_error path tokens header.first
           (Printf.sprintf "the module name %s does not match the file name %s"
              name path))
  | None when Option.is_some (Lex.source_suffix path) ->
      check_inferred_module_name path tokens name
  | Some _ | None -> ());
  Hashtbl.replace session.Session.modules name Session.Checking;
  checked_root session name
    (check_module ?boundary session ~load ~solve ~interact ~observe ~navigation
       ~root:true ~library ~path ~name tokens file)

module Checkpoint = Elab_checkpoints

type checkpoint = Checkpoint.t
type resumption = Checkpoint.plan

(* Whether a check of [file] can continue from [checkpoint]: see
   [Elab_checkpoints]. *)
let admits checkpoint ?(library = No_library) ~path ~navigating file =
  Checkpoint.admit checkpoint ~path ~library ~navigating
    ~imports_only:(imports_only file) file

(* Continue the check that [plan] admits with a budget of [max_steps]: the
   restored session, its navigation, and the rest of the check, which
   returns the root's warnings. [None] when a check from the start would
   run out of steps before the checkpoint. *)
let resume ?boundary plan ~max_steps ~load ?(library = No_library) ~path () =
  let name = root_name ~path plan.Checkpoint.file in
  Option.map
    (fun (session, navigation, continue) ->
      (session, navigation, fun () -> checked_root session name (continue ())))
    (resume_module ?boundary plan ~max_steps ~load ~library ~path)

(* What the names of the checked root module resolved to, for editors. *)
let global_kind, highlights, navigation =
  Elab_navigation.(global_kind, highlights, index)
