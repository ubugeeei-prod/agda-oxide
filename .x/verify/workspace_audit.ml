(* Audits of the workspace inventory: authored filenames and sizes, the dependency
   boundaries of the Dune libraries, and the licenses of the locked crates. *)

let fail, read_file, run_stdout = Logged_command.(fail, read_file, run_stdout)

let files, suffix, implementation_roots =
  Inventory.(files, suffix, implementation_roots)

let valid_name name =
  name <> ""
  && String.for_all
       (function 'a' .. 'z' | '0' .. '9' | '_' | '.' -> true | _ -> false)
       name

let filename_problem path =
  let name = Filename.basename path in
  let directory = Filename.dirname path in
  if
    String.starts_with ~prefix:".x/fixtures/git/" path
    (* The owner's design handoff keeps the names it was delivered with. *)
    || String.starts_with ~prefix:"web/brand/public/design/" path
  then None
  else if suffix ".snap" name && Filename.basename directory <> ".snap" then
    Some ("snapshot must be in .snap/: " ^ path)
  else if
    (not (List.mem name [ "README.md"; "dune"; "dune-project" ]))
    && (not (suffix ".agdai" name))
    (* Agda requires the extension of a library file. *)
    && (not
          (suffix ".agda-lib" name
          && valid_name (Filename.remove_extension name)))
    && (not
          (directory = "lib/cranelift"
          && List.mem name [ "Cargo.toml"; "Cargo.lock" ]))
    (* Zed builds its extension from the crate's manifest. *)
    && (not (directory = "agda-oxide/editors/zed" && name = "Cargo.toml"))
    && (not
          (directory = "web"
          && List.mem name [ "pnpm-lock.yaml"; "pnpm-workspace.yaml" ]))
    && not (valid_name name)
  then Some ("unaligned filename: " ^ path)
  else None

(* The site's apps sit outside the implementation roots but follow the same
   naming and dependency rules. *)
let audited_roots = implementation_roots @ List.filter Sys.file_exists [ "web" ]

let check_naming () =
  List.concat_map files (audited_roots @ [ ".x/fixtures/owned" ])
  |> List.iter (fun path -> Option.iter fail (filename_problem path))

(* Count physical lines including blank lines and an unterminated final line.
   Both LF and CRLF end in one LF. *)
let physical_lines source =
  let rec count offset n =
    match String.index_from_opt source offset '\n' with
    | Some i -> count (i + 1) (n + 1)
    | None -> if offset = String.length source then n else n + 1
  in
  count 0 0

let authored_source path =
  path <> "web/pnpm-lock.yaml"
  && (not
        (List.exists
           (fun prefix -> String.starts_with ~prefix path)
           [
             ".x/fixtures/git/";
             "web/agda_demo/generated/";
             "web/docs/generated/";
             "web/editor/generated/";
             "web/brand/public/design/";
           ]))
  && (List.mem (Filename.basename path)
        [ "x"; "dune"; "dune-project"; "dune-workspace" ]
     || List.mem (Filename.extension path)
          [
            ".ml";
            ".mli";
            ".ocaml";
            ".agda";
            ".agda-lib";
            ".rs";
            ".c";
            ".h";
            ".wat";
            ".js";
            ".mjs";
            ".cjs";
            ".ts";
            ".mts";
            ".tsx";
            ".jsx";
            ".css";
            ".html";
            ".nix";
            ".ps1";
            ".sh";
            ".yml";
            ".yaml";
            ".inc";
            ".dune";
          ])

let line_limit = 666

let line_violations ~read paths =
  paths
  |> List.filter_map (fun path ->
         if not (authored_source path) then None
         else
           let count = physical_lines (read path) in
           if count <= line_limit then None else Some (count, path))
  |> List.sort (fun (left, a) (right, b) ->
         match Int.compare right left with
         | 0 -> String.compare a b
         | order -> order)
  |> List.map (fun (count, path) ->
         Printf.sprintf "%s: %d lines (limit %d)" path count line_limit)

let check_lines () =
  (* The general inventory skips the entire fixture tree. Include its
     harnesses and owned examples without descending into gitlinks. *)
  let fixtures =
    Inventory.sorted_entries ".x/fixtures"
    |> List.filter (fun name -> name <> "git" && name <> ".snap")
    |> List.map (Filename.concat ".x/fixtures")
  in
  let root =
    Inventory.sorted_entries "."
    |> List.filter (fun path ->
           path = ".github"
           || (authored_source path && not (Sys.is_directory path)))
  in
  let paths = List.concat_map files (root @ audited_roots @ fixtures) in
  match line_violations ~read:read_file paths with
  | [] -> ()
  | violations ->
      fail
        (Printf.sprintf "Files exceeding the line limit (%d)\n%s"
           (List.length violations)
           (String.concat "\n" violations))

let check_dependencies () =
  let require = function Ok value -> value | Error message -> fail message in
  let declarations =
    List.concat_map files audited_roots
    |> List.filter (fun path -> Filename.basename path = "dune")
    |> Dependency_policy.check_libraries ~read:read_file
    |> require
  in
  run_stdout [ "dune"; "describe"; "external-lib-deps" ]
  |> Dependency_policy.check_report declarations
  |> require

let check_licenses () =
  let metadata =
    run_stdout
      [
        "cargo";
        "metadata";
        "--manifest-path";
        "lib/cranelift/Cargo.toml";
        "--locked";
        "--format-version";
        "1";
      ]
  in
  let notices = read_file "lib/cranelift/notices.md" in
  match
    Cargo.check ~read:read_file
      ~files:(fun directory -> Sys.readdir directory |> Array.to_list)
      ~metadata ~notices
  with
  | Ok count -> count
  | Error message -> fail ("Cranelift license audit: " ^ message)
