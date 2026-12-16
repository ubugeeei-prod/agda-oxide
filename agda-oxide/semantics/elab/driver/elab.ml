include Elab_modules

(* The first declaration after the leading OPTIONS pragmas, if the session
   holds only imports when it is reached. An import written before the header
   comes before the module's parameters. One in the body comes after them, so
   the module must have none. *)
let leading_import file =
  let tokens = Parse.tokens file in
  let rec after_options = function
    | declaration :: rest when options_pragma tokens declaration ->
        after_options rest
    | rest -> rest
  in
  let first =
    match (after_options (Parse.preamble file), Parse.header file) with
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
  let rec after_options = function
    | declaration :: rest when options_pragma tokens declaration ->
        after_options rest
    | rest -> rest
  in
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
    | None -> imports [] (after_options (Parse.declarations file))
    | Some (_, parameters) -> (
        match
          (imports [] (after_options (Parse.preamble file)), parameters)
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

(* What kind of definition a global is, for navigation and highlighting. *)
let global_kind (session : session) id =
  let global = Term.global session.Session.core id in
  if id = session.set_id then Navigation.Sort
  else if Session.Ids.mem session.macros id then Navigation.Macro
  else if
    Session.Ids.mem session.fields id || Session.Ids.mem session.field_names id
  then Navigation.Field
  else
    match global.Term.definition with
    | Term.Axiom -> Navigation.Postulate
    | Term.Function _ -> Navigation.Function
    | Term.Datatype info ->
        if info.Term.record then Navigation.Record else Navigation.Datatype
    | Term.Constructor _ -> Navigation.Constructor
    | Term.Primitive _ -> Navigation.Primitive

(* The kind of each recorded occurrence, without printing anything: what a
   highlighter needs after every check. A name is from the library when an
   embedded builtin module or the kernel declares it, and an occurrence is a
   declaration when it is the name's own site in the root module. *)
let highlights (session : session) (recorder : Resolutions.t) =
  let root_path =
    match recorder.Resolutions.root with
    | Some (_, _, path) -> path
    | None -> ""
  in
  let library (site : Navigation.site option) =
    match site with
    | Some site -> Option.is_some (Navigation.builtin_module ~path:site.path)
    | None -> true
  in
  let declaration start (site : Navigation.site option) =
    match site with
    | Some site -> site.site_start = start && String.equal site.path root_path
    | None -> false
  in
  let global start id =
    let site = Resolutions.Ints.find_opt recorder.sites id in
    (global_kind session id, library site, declaration start site)
  in
  Resolutions.Ints.fold
    (fun start (length, target) highlights ->
      let kind, library, declaration =
        match target with
        | Resolutions.Global id -> global start id
        | Resolutions.Constructors (id :: _) -> global start id
        | Resolutions.Constructors [] -> (Navigation.Constructor, false, false)
        | Resolutions.Local _ -> (Navigation.Variable, false, false)
        | Resolutions.Generalizable index ->
            ( Navigation.Generalizable,
              false,
              declaration start
                (Resolutions.Ints.find_opt recorder.generalizable_sites index)
            )
        | Resolutions.Module name ->
            let site = Hashtbl.find_opt recorder.module_sites name in
            (Navigation.Module, library site, declaration start site)
        | Resolutions.Sort _ -> (Navigation.Sort, true, false)
        | Resolutions.Literal _ -> (Navigation.Literal, false, false)
      in
      {
        Navigation.offset = start;
        width = length;
        role = kind;
        library;
        declaration;
      }
      :: highlights)
    recorder.uses []
  |> List.sort (fun (left : Navigation.highlight) right ->
         Int.compare left.offset right.offset)

(* The index of what the root module's names resolved to, with every symbol
   printed now: the index keeps no part of the session. Printing has its own
   step allowance, after which the checker's counters are restored, so
   building the index leaves the check's results as they were. Printed text
   is bounded per symbol and in all. *)
let navigation (session : session) (recorder : Resolutions.t) =
  let core = session.Session.core in
  let fuel = core.Term.fuel and depth = core.depth in
  let remaining = ref (4 * 1024 * 1024) in
  let truncated = ref recorder.Resolutions.truncated in
  let bounded text =
    let text =
      let limit = Utf8.prefix_length text ~limit:2048 in
      if limit = String.length text then text else String.sub text 0 limit ^ "…"
    in
    if String.length text > !remaining then (
      truncated := true;
      None)
    else (
      remaining := !remaining - String.length text;
      Some text)
  in
  let print names term =
    match
      Print.print ~arguments:Print.Arguments.Visible
        ~meta_name:(fun meta -> Session.Ids.find_opt session.meta_names meta)
        core names term
    with
    | text -> bounded text
    | exception
        ( Term.Resource_exhausted _ | Term.Internal _ | Invalid_argument _
        | Not_found | Failure _ | Stack_overflow ) ->
        None
  in
  let module_of qualified =
    match String.rindex_opt qualified '.' with
    | Some dot when dot > 0 -> Some (String.sub qualified 0 dot)
    | _ -> None
  in
  let kind = global_kind session in
  (* A source without a header or a file has no module name of its own:
     its names are shown unqualified. *)
  let anonymous =
    match recorder.root with
    | Some (_, name, _) when String.length name > 0 && name.[0] = '<' ->
        Some (name ^ ".")
    | Some _ | None -> None
  in
  let shown qualified =
    match anonymous with
    | Some prefix when String.starts_with ~prefix qualified ->
        String.sub qualified (String.length prefix)
          (String.length qualified - String.length prefix)
    | Some prefix when String.equal prefix (qualified ^ ".") -> ""
    | Some _ | None -> qualified
  in
  let shown_module = function
    | Some name when Option.is_some anonymous && shown name = "" -> None
    | Some name -> Some (shown name)
    | None -> None
  in
  (* The constructors or fields a hover lists beside a declaration, and the
     datatype or record of a constructor or field. *)
  let relation id (entry : Term.global) =
    let short id = Term.short_name (Term.global core id).Term.name in
    let members ids =
      Array.to_list ids
      |> List.filteri (fun index _ -> index < 16)
      |> List.map (fun member ->
             {
               Navigation.member_name = short member;
               member_type =
                 (match
                    Eval.quote core 0 (Term.global core member).type_value
                  with
                 | term -> print [] term
                 | exception
                     ( Term.Resource_exhausted _ | Term.Internal _
                     | Invalid_argument _ | Not_found | Failure _
                     | Stack_overflow ) ->
                     None);
             })
    in
    match entry.Term.definition with
    | Term.Datatype { Term.record = false; constructors; _ } ->
        Navigation.Constructors (members constructors)
    | Term.Datatype { Term.record = true; projections; _ } ->
        Navigation.Fields (members projections)
    | Term.Constructor { Term.datatype; _ } ->
        Navigation.Constructor_of (short datatype)
    | _ -> (
        match Session.Ids.find_opt session.Session.fields id with
        | Some (record, _) -> Navigation.Field_of (short record)
        | None -> Navigation.Unrelated)
  in
  let globals = Resolutions.Ints.create 64 in
  let global id =
    match Resolutions.Ints.find_opt globals id with
    | Some symbol -> symbol
    | None ->
        let entry = Term.global core id in
        let site = Resolutions.Ints.find_opt recorder.sites id in
        let symbol =
          {
            Navigation.name = Term.short_name entry.Term.name;
            qualified = shown entry.name;
            kind = kind id;
            type_ =
              (* Read back the value, so that solved metavariables of the
                 signature show their solutions. *)
              (match Eval.quote core 0 entry.type_value with
              | term -> print [] term
              | exception
                  ( Term.Resource_exhausted _ | Term.Internal _
                  | Invalid_argument _ | Not_found | Failure _ | Stack_overflow
                    ) ->
                  print [] entry.type_);
            module_name =
              shown_module
                (match site with
                | Some site -> Some site.Navigation.site_module
                | None -> module_of entry.name);
            builtins =
              Option.value
                (Resolutions.Ints.find_opt recorder.builtins id)
                ~default:[];
            site;
            relation = relation id entry;
          }
        in
        Resolutions.Ints.replace globals id symbol;
        symbol
  in
  let root_module =
    match recorder.root with
    | Some (_, name, _) -> shown_module (Some name)
    | None -> None
  in
  let written start length =
    match recorder.root with
    | Some (tokens, _, _) ->
        Option.value ~default:""
          (Source.slice (Lex.source tokens) ~start ~length)
    | None -> ""
  in
  (* Uses of one binder in one context share the printed type. *)
  let local_types = Resolutions.Ints.create 64 in
  let local_type site (local : Resolutions.local) =
    let key =
      match site with Some site -> site.Navigation.site_start | None -> -1
    in
    let known =
      Option.value (Resolutions.Ints.find_opt local_types key) ~default:[]
    in
    match
      List.find_opt
        (fun ((other : Resolutions.local), _) ->
          other.type_ == local.type_
          && other.binders == local.binders
          && other.level = local.level)
        known
    with
    | Some (_, text) -> text
    | None ->
        let text =
          match Eval.quote core local.level local.type_ with
          | term ->
              print
                (List.map
                   (fun (binder : Term.binder) -> binder.Term.name)
                   local.binders)
                term
          | exception
              ( Term.Resource_exhausted _ | Term.Internal _ | Invalid_argument _
              | Not_found | Failure _ | Stack_overflow ) ->
              None
        in
        (* Keep a few recent contexts per binder, so the search is short. *)
        let recent = List.filteri (fun index _ -> index < 7) known in
        Resolutions.Ints.replace local_types key ((local, text) :: recent);
        text
  in
  let binders =
    Resolutions.binder_sites recorder
      (Resolutions.Ints.fold
         (fun start (_, target) uses ->
           match target with
           | Resolutions.Local local -> (start, local.name) :: uses
           | _ -> uses)
         recorder.uses [])
  in
  let symbol start length = function
    | Resolutions.Global id -> global id
    | Resolutions.Constructors ids ->
        let candidates = List.map global ids in
        let first = List.hd candidates in
        {
          first with
          Navigation.type_ = None;
          qualified =
            String.concat " or "
              (List.map
                 (fun (symbol : Navigation.symbol) -> symbol.qualified)
                 candidates);
        }
    | Resolutions.Local local ->
        let site = Resolutions.Ints.find_opt binders start in
        {
          Navigation.name = local.name;
          qualified = local.name;
          kind = Navigation.Variable;
          type_ = local_type site local;
          module_name = root_module;
          builtins = [];
          relation = Navigation.Unrelated;
          site;
        }
    | Resolutions.Generalizable index ->
        let variable = session.Session.generalizables.(index) in
        let type_ =
          let tokens = variable.Session.variable_tokens in
          let first = Lex.token tokens variable.variable_type.first
          and last = Lex.token tokens variable.variable_type.last in
          Option.bind
            (Source.slice (Lex.source tokens) ~start:first.#start
               ~length:(last.#start + last.#length - first.#start))
            bounded
        in
        let site =
          Resolutions.Ints.find_opt recorder.generalizable_sites index
        in
        {
          Navigation.name = variable.variable;
          qualified = variable.variable;
          kind = Navigation.Generalizable;
          type_;
          module_name =
            Option.map (fun site -> site.Navigation.site_module) site;
          builtins = [];
          relation = Navigation.Unrelated;
          site;
        }
    | Resolutions.Module name ->
        {
          Navigation.name = Term.short_name name;
          qualified = name;
          kind = Navigation.Module;
          type_ = None;
          module_name = Some name;
          builtins = [];
          relation = Navigation.Unrelated;
          site = Hashtbl.find_opt recorder.module_sites name;
        }
    | Resolutions.Sort name ->
        {
          Navigation.name;
          qualified = "Agda.Primitive." ^ name;
          kind = Navigation.Sort;
          type_ = None;
          module_name = Some "Agda.Primitive";
          builtins = [];
          relation = Navigation.Unrelated;
          site = None;
        }
    | Resolutions.Literal (builtin, id) ->
        let type_symbol = global id in
        {
          Navigation.name = written start length;
          qualified = "";
          kind = Navigation.Literal;
          type_ = Some type_symbol.name;
          module_name = type_symbol.module_name;
          builtins = [ builtin ];
          relation = Navigation.Unrelated;
          site = type_symbol.site;
        }
  in
  core.fuel <- 1_000_000;
  let occurrences =
    Fun.protect
      ~finally:(fun () ->
        core.fuel <- fuel;
        core.depth <- depth)
      (fun () ->
        Resolutions.Ints.fold
          (fun start (length, target) occurrences ->
            { Navigation.start; length; symbol = symbol start length target }
            :: occurrences)
          recorder.uses [])
  in
  let source_length =
    match recorder.root with
    | Some (tokens, _, _) -> Source.length (Lex.source tokens)
    | None -> 0
  in
  Navigation.build ~source_length ~truncated:!truncated occurrences
