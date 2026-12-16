module Manifest = Install_manifest
module Recipes = Editor_recipes

type assets = { digest : string; files : (string * string) list }

type files = {
  read : string -> (string option, string) result;
  exists : string -> bool;
}

type change =
  | Write of {
      path : string;
      before : string option;
      after : string;
      backup : bool;
    }
  | Delete of { path : string; before : string }
  | Prune of string
  | Run of { command : string; arguments : string list }

type plan = {
  editor : Host_paths.editor;
  changes : change list;
  problems : string list;
  warnings : string list;
  notes : string list;
  snippets : (string * string) list;
}

let backup_path path = path ^ ".ag2o-backup"

let editor_assets assets editor =
  let prefix = Host_paths.editor_name editor ^ "/" in
  List.filter_map
    (fun (path, contents) ->
      if String.starts_with ~prefix path then
        let length = String.length prefix in
        Some (String.sub path length (String.length path - length), contents)
      else None)
    assets.files

let bundled assets editor =
  (not (Recipes.needs_assets editor)) || editor_assets assets editor <> []

let installed paths (files : files) editor =
  match files.read (Host_paths.manifest paths editor) with
  | Error message -> Error message
  | Ok None -> Ok None
  | Ok (Some text) -> Result.map Option.some (Manifest.parse text)

(* {1 Staged file contents}

   Edits to the same file compose: each target reads what the previous one
   planned. Every path keeps its original contents for the final comparison. *)

type staging = {
  files : files;
  originals : (string, string option) Hashtbl.t;
  planned : (string, string option) Hashtbl.t;
  mutable order : string list;
  mutable backups : string list;  (** Paths whose replacement keeps a copy. *)
  mutable deleted : string list;
  mutable problems : string list;
}

let staging files =
  {
    files;
    originals = Hashtbl.create 16;
    planned = Hashtbl.create 16;
    order = [];
    backups = [];
    deleted = [];
    problems = [];
  }

let problem staging message = staging.problems <- message :: staging.problems

let original staging path =
  match Hashtbl.find_opt staging.originals path with
  | Some contents -> contents
  | None ->
      let contents =
        match staging.files.read path with
        | Ok contents -> contents
        | Error message ->
            problem staging (path ^ ": " ^ message);
            None
      in
      Hashtbl.replace staging.originals path contents;
      contents

let current staging path =
  match Hashtbl.find_opt staging.planned path with
  | Some contents -> contents
  | None -> original staging path

let plan_contents staging path contents =
  ignore (original staging path : string option);
  if not (Hashtbl.mem staging.planned path) then
    staging.order <- path :: staging.order;
  Hashtbl.replace staging.planned path contents

let keep_backup staging path = staging.backups <- path :: staging.backups

let edit staging path operation =
  let text = Option.value (current staging path) ~default:"" in
  match operation text with
  | Ok edited ->
      if original staging path <> None then keep_backup staging path;
      plan_contents staging path (Some edited)
  | Error message -> problem staging (path ^ ": " ^ message)

let delete staging path =
  if current staging path <> None then (
    plan_contents staging path None;
    staging.deleted <- path :: staging.deleted)

(* Directories that setup may remove once empty: never a home or
   configuration root, nor one of their ancestors. *)
let prunable paths =
  let open_roots =
    let ({ home; config_home; data_home; application_data; _ } : Host_paths.t) =
      paths
    in
    [
      home;
      config_home;
      data_home;
      application_data;
      Host_paths.helix_config paths;
      Host_paths.zed_config paths;
      Host_paths.neovim_config paths;
    ]
    @ Host_paths.emacs_directories paths
  in
  fun directory ->
    not
      (List.exists
         (fun root -> String.starts_with ~prefix:directory root)
         open_roots)

let prunes paths deleted =
  let prunable = prunable paths in
  let rec parents directory found =
    let parent = Filename.dirname directory in
    if (not (prunable directory)) || String.equal parent directory then found
    else parents parent (directory :: found)
  in
  List.concat_map (fun path -> parents (Filename.dirname path) []) deleted
  |> List.sort_uniq (fun a b ->
         compare (String.length b, b) (String.length a, a))
  |> List.map (fun directory -> Prune directory)

let changes staging =
  List.rev staging.order
  |> List.filter_map (fun path ->
         let before = original staging path in
         match Hashtbl.find staging.planned path with
         | None -> Option.map (fun before -> Delete { path; before }) before
         | Some after when Some after = before -> None
         | Some after ->
             let backup = before <> None && List.mem path staging.backups in
             Some (Write { path; before; after; backup }))

(* {1 Setup} *)

let entry_of_target : Recipes.target -> Manifest.entry = function
  | Owned { path; _ } | Generated { path; _ } -> File path
  | Block { path; comment; _ } -> Block { path; comment }
  | Member { path; keys; _ } -> Member { path; keys }
  | Extension { command; id; _ } -> Extension { command; id }

let snippet : Recipes.target -> (string * string) option = function
  | Owned _ | Extension _ -> None
  | Generated { path; contents } -> Some (path, contents)
  | Block { path; body; _ } -> Some (path, body)
  | Member { path; keys; value } ->
      Some (path, "\"" ^ String.concat "\" > \"" keys ^ "\": " ^ value)

let undo staging (entry : Manifest.entry) =
  match entry with
  | File path ->
      delete staging path;
      None
  | Block { path; comment } ->
      if current staging path <> None then (
        edit staging path (Config_text.remove_block ~comment);
        (* A file that held only the block was created by setup. *)
        match current staging path with
        | Some text when String.trim text = "" -> delete staging path
        | Some _ | None -> ());
      None
  | Member { path; keys } ->
      if current staging path <> None then
        edit staging path (Config_text.remove_json_member ~path:keys);
      None
  | Extension { command; id } ->
      Some (Run { command; arguments = [ "--uninstall-extension"; id ] })

let apply_target staging ~force ~previously ~fresh (target : Recipes.target) =
  match target with
  | Owned { path; contents } | Generated { path; contents } ->
      (match original staging path with
      | Some existing
        when existing <> contents
             && not (List.mem (Manifest.File path : Manifest.entry) previously)
        ->
          if force then (
            keep_backup staging path;
            plan_contents staging path (Some contents))
          else
            problem staging
              (path
             ^ " exists and was not installed by ag2o; rerun with --force to \
                replace it after a backup")
      | Some _ | None -> plan_contents staging path (Some contents));
      None
  | Block { path; comment; body } ->
      edit staging path (Config_text.set_block ~comment ~body);
      None
  | Member { path; keys; value } ->
      edit staging path (Config_text.set_json_member ~path:keys ~value);
      None
  | Extension { command; package; id } ->
      let entry : Manifest.entry = Extension { command; id } in
      if fresh || not (List.mem entry previously) then
        Some
          (Run
             {
               command;
               arguments = [ "--install-extension"; package; "--force" ];
             })
      else None

let finish paths staging ~editor ~manifest ~commands ~warnings ~notes ~snippets
    =
  let manifest_path = Host_paths.manifest paths editor in
  (match manifest with
  | Some manifest -> plan_contents staging manifest_path (Some manifest)
  | None -> delete staging manifest_path);
  let problems = List.rev staging.problems in
  {
    editor;
    changes =
      (if problems = [] then
         changes staging @ prunes paths staging.deleted @ commands
       else []);
    problems;
    warnings;
    notes;
    snippets;
  }

let setup paths ~server ~assets ~commands ~force (files : files) editor =
  let staging = staging files in
  let previous =
    match installed paths files editor with
    | Ok manifest -> manifest
    | Error message ->
        problem staging (Host_paths.manifest paths editor ^ ": " ^ message);
        None
  in
  let previously =
    match previous with Some manifest -> manifest.entries | None -> []
  in
  let recipe =
    Recipes.recipe paths ~server
      ~assets:(editor_assets assets editor)
      ~commands
      ~exists:(fun path -> files.exists path)
      ~read:(fun path -> Option.join (Result.to_option (files.read path)))
      editor
  in
  match recipe with
  | Error (Not_bundled reason) ->
      finish paths staging ~editor ~manifest:None ~commands:[] ~warnings:[]
        ~notes:[] ~snippets:[]
      |> fun plan -> { plan with changes = []; problems = [ reason ] }
  | Ok { targets; notes; warnings } ->
      let fresh =
        match previous with
        | Some manifest -> manifest.assets <> assets.digest
        | None -> true
      in
      let entries = List.map entry_of_target targets in
      let removals =
        List.filter_map (undo staging)
          (List.filter (fun entry -> not (List.mem entry entries)) previously)
      in
      let installs =
        List.filter_map (apply_target staging ~force ~previously ~fresh) targets
      in
      let manifest =
        Manifest.render { editor; assets = assets.digest; server; entries }
      in
      finish paths staging ~editor ~manifest:(Some manifest)
        ~commands:(removals @ installs) ~warnings ~notes
        ~snippets:(List.filter_map snippet targets)

let uninstall paths (files : files) editor =
  let staging = staging files in
  match installed paths files editor with
  | Error message ->
      problem staging (Host_paths.manifest paths editor ^ ": " ^ message);
      finish paths staging ~editor ~manifest:None ~commands:[] ~warnings:[]
        ~notes:[] ~snippets:[]
  | Ok None ->
      {
        editor;
        changes = [];
        problems = [];
        warnings = [];
        notes = [];
        snippets = [];
      }
  | Ok (Some manifest) ->
      let commands = List.filter_map (undo staging) manifest.entries in
      finish paths staging ~editor ~manifest:None ~commands ~warnings:[]
        ~notes:[] ~snippets:[]

(* {1 Reports} *)

let describe ?(shown = Fun.id) = function
  | Write { path; before = None; _ } -> "create " ^ shown path
  | Write { path; backup = true; _ } ->
      "update " ^ shown path ^ " (backup: " ^ shown (backup_path path) ^ ")"
  | Write { path; _ } -> "update " ^ shown path
  | Delete { path; _ } -> "remove " ^ shown path
  | Prune directory -> "remove empty directory " ^ shown directory
  | Run { command; arguments } ->
      "run " ^ String.concat " " (command :: arguments)

let diff ~before ~after =
  let lines text = Array.of_list (String.split_on_char '\n' text) in
  let before = lines before and after = lines after in
  let rec common_prefix i =
    if
      i < Array.length before
      && i < Array.length after
      && before.(i) = after.(i)
    then common_prefix (i + 1)
    else i
  in
  let prefix = common_prefix 0 in
  let rec common_suffix i =
    let b = Array.length before - 1 - i and a = Array.length after - 1 - i in
    if b >= prefix && a >= prefix && before.(b) = after.(a) then
      common_suffix (i + 1)
    else i
  in
  let suffix = common_suffix 0 in
  let slice array marker =
    Array.to_list
      (Array.sub array prefix (Array.length array - prefix - suffix))
    |> List.map (fun line -> marker ^ line)
  in
  slice before "- " @ slice after "+ "
