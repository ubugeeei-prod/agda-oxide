let describe, require, equal_string = Test.(describe, require, equal_string)
let fail = Test.fail

let () =
  if Sys.getenv_opt "AGX_ENTRY_CHILD" = Some "1" then (
    Array.to_list Sys.argv |> List.tl
    |> List.iter (fun argument -> Printf.printf "%S\n" argument);
    exit 23);
  describe "entry" @@ fun it ->
  let self = Exec.absolute Sys.executable_name in
  let launcher =
    match Array.to_list Sys.argv with
    | [ _; source ] -> Exec.absolute source
    | _ -> fail "entry_test expects the POSIX launcher source"
  in
  let rec directory path =
    if not (Sys.file_exists path) then (
      directory (Filename.dirname path);
      Unix.mkdir path 0o700)
  in
  let arguments =
    [ "--plan"; "bench"; "two words"; "a\"b"; "$(literal)"; ""; "line\nbreak" ]
  in
  let environment path =
    Exec.environment_with [ ("PATH", Some path); ("AGX_ENTRY_CHILD", Some "1") ]
  in
  let fixture action =
    Exec.with_directory (fun parent ->
        let root = Filename.concat parent "project with spaces" in
        Unix.mkdir root 0o700;
        let entry = Filename.concat root "x" in
        let contents = In_channel.with_open_bin launcher In_channel.input_all in
        Out_channel.with_open_bin entry (fun output ->
            output_string output contents);
        Unix.chmod entry 0o700;
        let path = Filename.concat root "path" in
        Unix.mkdir path 0o700;
        action root entry path)
  in
  let expect_forwarding entry path prefix =
    let result =
      Exec.run ~environment:(environment path) (entry :: arguments)
    in
    require (result.status = Exec.Exited 23) (result.stdout ^ result.stderr);
    let expected =
      prefix @ arguments |> List.map (Printf.sprintf "%S\n") |> String.concat ""
    in
    equal_string ~expected result.stdout;
    equal_string ~expected:"" result.stderr
  in
  it "should ensure that native execution needs no PATH tools" (fun () ->
      fixture (fun root entry path ->
          let native = Filename.concat root "_build/default/.x/x.exe" in
          directory (Filename.dirname native);
          Unix.symlink self native;
          expect_forwarding entry path []));
  it "should bootstrap when either task source is newer than the native binary"
    (fun () ->
      List.iter
        (fun file ->
          fixture (fun root entry path ->
              let native = Filename.concat root "_build/default/.x/x.exe" in
              let source = Filename.concat root file in
              directory (Filename.dirname native);
              directory (Filename.dirname source);
              Out_channel.with_open_bin native (fun channel ->
                  output_string channel "#!/bin/sh\nexit 24\n");
              Unix.chmod native 0o700;
              Out_channel.with_open_bin source (fun _ -> ());
              Unix.utimes native 100. 100.;
              Unix.utimes source 200. 200.;
              Unix.symlink self (Filename.concat path "nix");
              expect_forwarding entry path [ "run"; ".#x"; "--" ];
              Unix.utimes native 300. 300.;
              let result =
                Exec.run ~environment:(environment path) (entry :: arguments)
              in
              require
                (result.status = Exec.Exited 24)
                "the fresh binary was bypassed"))
        [ ".x/x.ml"; ".x/dev_environment.ml"; ".x/test_run.ml" ]);
  it "should ensure that every bootstrap preserves argv and exit status"
    (fun () ->
      List.iter
        (fun (program, prefix) ->
          fixture (fun _ entry path ->
              Unix.symlink self (Filename.concat path program);
              expect_forwarding entry path prefix))
        [
          ("nix", [ "run"; ".#x"; "--" ]);
          ( "ocaml",
            [ "-I"; "+unix"; "unix.cma"; ".x/bootstrap.ocaml"; "--system" ] );
          ( "opam",
            [
              "exec";
              "--";
              "ocaml";
              "-I";
              "+unix";
              "unix.cma";
              ".x/bootstrap.ocaml";
              "--system";
            ] );
        ]);
  it "should ensure that missing tools fail clearly" (fun () ->
      fixture (fun root entry path ->
          directory (Filename.concat root "_build/default/.x/x.exe");
          let result =
            Exec.run ~environment:(environment path) [ entry; "setup" ]
          in
          require (result.status = Exec.Exited 1) "missing tools did not fail";
          require
            (Test.contains result.stderr "install Nix or OCaml and opam")
            "bootstrap failure lost its prerequisites"))
