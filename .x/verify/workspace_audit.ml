(* Audits of the workspace inventory: authored filenames, the dependency
   boundaries of the Dune libraries, and the licenses of the locked crates. *)

let fail, read_file, run, run_stdout =
  Logged_command.(fail, read_file, run, run_stdout)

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
    || String.starts_with ~prefix:"apps/brand/public/design/" path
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
    && (not
          (directory = "apps"
          && List.mem name [ "pnpm-lock.yaml"; "pnpm-workspace.yaml" ]))
    && not (valid_name name)
  then Some ("unaligned filename: " ^ path)
  else None

(* The site's apps sit outside the implementation roots but follow the same
   naming and dependency rules. *)
let audited_roots =
  implementation_roots @ List.filter Sys.file_exists [ "apps" ]

let check_naming () =
  List.concat_map files (audited_roots @ [ ".x/fixtures/owned" ])
  |> List.iter (fun path -> Option.iter fail (filename_problem path))

let check_dependencies () =
  let require = function Ok value -> value | Error message -> fail message in
  let declarations =
    List.concat_map files audited_roots
    |> List.filter (fun path -> Filename.basename path = "dune")
    |> Dependency_policy.check_libraries ~read:read_file
    |> require
  in
  run [ "dune"; "describe"; "external-lib-deps" ]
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
