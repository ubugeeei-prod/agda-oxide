let fail, require = Test.(fail, require)

type section = Commands | Recursion | Data | Abi | Tooling | Editor

let section = function
  | "commands" -> Commands
  | "recursion" -> Recursion
  | "data" -> Data
  | "abi" -> Abi
  | "tooling" -> Tooling
  | "editor" -> Editor
  | value -> fail ("unknown CLI test section: " ^ value)

let absolute path =
  if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path
  else path

let program, fixtures, selected =
  match Array.to_list Sys.argv with
  | [ _; program; identity; naturals; recursion ] ->
      (program, [ identity; naturals; recursion ], None)
  | [ _; program; identity; naturals; recursion; selected ] ->
      (program, [ identity; naturals; recursion ], Some (section selected))
  | _ ->
      fail
        "agx_test expects the executable, three fixtures, and a section if \
         selected"

let executable = absolute program
let fixtures = List.map absolute fixtures

let run_with_exit ?environment ?input code arguments =
  let result = Exec.run ?environment ?input (executable :: arguments) in
  require
    (result.status = Exec.Exited code)
    (Printf.sprintf "expected exit %d: %s%s" code result.stdout result.stderr);
  result

let containing text fragment =
  require
    (Test.contains text fragment)
    (Printf.sprintf "missing %S in %S" fragment text)

let snapshot name actual =
  let file = ".snap/" ^ name ^ ".snap" in
  Snap.check ~file ~path:("agda-oxide/bin/" ^ file) actual

let write path text =
  Out_channel.with_open_bin path (fun channel -> output_string channel text)

let without_path =
  Unix.environment () |> Array.to_list
  |> List.filter (fun value -> not (String.starts_with ~prefix:"PATH=" value))
  |> fun retained -> Array.of_list ("PATH=/nonexistent" :: retained)

let register it =
  it "should print help and version and check fixtures without PATH" (fun () ->
      containing (run_with_exit 0 [ "--help" ]).stdout "Usage: ag2o";
      containing (run_with_exit 0 [ "--version" ]).stdout "ag2o (development)";
      List.iter2
        (fun fixture declarations ->
          containing
            (run_with_exit ~environment:without_path 0 [ "check"; fixture ])
              .stdout
            (Printf.sprintf "(%d definitions)" declarations))
        fixtures [ 2; 6; 10 ])
