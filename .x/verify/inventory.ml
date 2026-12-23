(* The workspace files that verification inspects, in sorted path order. *)

let sorted_entries directory =
  Sys.readdir directory |> Array.to_list |> List.sort String.compare

let rec files path =
  if path = ".x/fixtures" then []
  else if Sys.is_directory path then
    sorted_entries path
    |> List.concat_map (fun name ->
           (* Installed packages and the site's build and test output are
              not authored. *)
           if
             List.mem name
               [
                 ".git";
                 "_build";
                 "__pycache__";
                 "node_modules";
                 "dist";
                 "playwright-report";
                 "test-results";
               ]
           then []
           else files (Filename.concat path name))
  else [ path ]

let with_extension extension path = Filename.remove_extension path ^ extension
let suffix extension path = Filename.check_suffix path extension

let implementation_roots =
  [ "lib"; "agda-oxide"; ".x" ] |> List.filter Sys.file_exists

let implementation path = suffix ".ml" path && not (suffix "_test.ml" path)

let tested implementation =
  Sys.file_exists (with_extension "_test.ml" implementation)
  || Sys.file_exists (with_extension "_test.sh" implementation)

let implementations () =
  let implementations =
    List.concat_map files implementation_roots |> List.filter implementation
  in
  if implementations = [] then
    Logged_command.fail "no implementations discovered";
  implementations

let owned_fixtures () =
  if not (Sys.file_exists ".x/fixtures") then []
  else
    sorted_entries ".x/fixtures"
    |> List.filter (fun name -> name <> "git" && name <> ".snap")
    |> List.concat_map (fun name -> files (Filename.concat ".x/fixtures" name))
