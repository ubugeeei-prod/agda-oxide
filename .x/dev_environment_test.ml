let describe, assert_eq = Test.(describe, assert_eq)
let require, equal_string, contains = Test.(require, equal_string, contains)
let executable = Filename.concat (Sys.getcwd ()) "x.exe"

(* This executable also stands in for the tools that x runs. *)
let mock_child () =
  match (Sys.getenv_opt "AGX_X_MOCK", Filename.basename Sys.argv.(0)) with
  | Some "1", ("opam" | "agda") ->
      Printf.printf "output=%s\n"
        (Option.value ~default:"missing" (Sys.getenv_opt "AGX_DEV_OUTPUT"));
      Printf.printf "shell=%s\n"
        (Option.value ~default:"missing" (Sys.getenv_opt "AGX_X_SHELL"));
      Printf.printf "temporary=%s\n"
        (Option.value ~default:"missing" (Sys.getenv_opt "TMPDIR"));
      Printf.printf "path=%s\n"
        (Option.value ~default:"missing" (Sys.getenv_opt "PATH"));
      exit 0
  | Some "1", "nix" -> (
      (* A development shell that counts its entries and prepends to PATH. *)
      match Array.to_list Sys.argv with
      | _ when Sys.getenv_opt "AGX_MOCK_NIX_EXIT" <> None ->
          exit (int_of_string (Sys.getenv "AGX_MOCK_NIX_EXIT"))
      | [ _; "develop"; "--profile"; profile; "--command"; "env"; "-0" ] ->
          Out_channel.with_open_bin profile ignore;
          Out_channel.with_open_gen [ Open_append; Open_creat; Open_binary ]
            0o600 "nix_entries.log" (fun channel ->
              output_string channel "develop\n");
          List.iter
            (fun entry -> print_string (entry ^ "\000"))
            [
              "AGX_DEV_SHELL=1";
              "AGX_X_SHELL=entered";
              "TMPDIR=/removed/with/the/shell";
              "PATH=/nix/store/missing/bin:"
              ^ Option.value ~default:"" (Sys.getenv_opt "PATH");
            ];
          exit 0
      | _ ->
          prerr_endline "unexpected nix invocation";
          exit 97)
  | _ -> ()

(* A workspace whose PATH holds only the mocked tools. *)
let with_workspace use =
  Exec.with_directory (fun root ->
      let tools = Filename.concat root "path" in
      Unix.mkdir tools 0o700;
      let self = Exec.absolute Sys.executable_name in
      List.iter
        (fun name -> Unix.symlink self (Filename.concat tools name))
        [ "nix"; "opam"; "agda" ];
      List.iter
        (fun name -> Exec.write_file (Filename.concat root name) "")
        [ "dune-workspace"; "flake.nix"; "flake.lock" ];
      Exec.in_directory root (fun () -> use tools))

let toolchain ?(extra = []) tools =
  let environment =
    Array.of_list ([ "PATH=" ^ tools; "AGX_X_MOCK=1"; "TMPDIR=/outer" ] @ extra)
  in
  Exec.run ~environment [ executable; "--output"; "compact"; "toolchain" ]

let entries () = Exec.read_file "nix_entries.log"

let () =
  mock_child ();
  describe "dev_environment" @@ fun it ->
  it "should enter the development shell once and keep global options"
    (fun () ->
      with_workspace (fun tools ->
          List.iter
            (fun _ ->
              let result = toolchain tools in
              require
                (result.status = Exec.Exited 0)
                (result.stdout ^ result.stderr);
              require
                (contains result.stdout "shell=entered")
                "the task did not run in the development shell";
              require
                (contains result.stdout "output=compact")
                "entering the shell dropped a global option")
            [ (); () ];
          (* The development shell is evaluated once. *)
          equal_string ~expected:"develop\n" (entries ())));
  it "should prepend the shell's PATH to the caller's own" (fun () ->
      with_workspace (fun tools ->
          let result = toolchain tools in
          require
            (contains result.stdout ("path=/nix/store/missing/bin:" ^ tools))
            result.stdout;
          require
            (contains result.stdout "temporary=/outer")
            "the shell's removed temporary directory reached the task"));
  it "should capture the shell again when the flake changes" (fun () ->
      with_workspace (fun tools ->
          ignore (toolchain tools);
          Exec.write_file "flake.lock" "changed";
          ignore (toolchain tools);
          equal_string ~expected:"develop\ndevelop\n" (entries ())));
  it "should exit with the status of a failing shell evaluation" (fun () ->
      with_workspace (fun tools ->
          let result = toolchain ~extra:[ "AGX_MOCK_NIX_EXIT=43" ] tools in
          assert_eq ~expected:(Exec.Exited 43) result.status;
          equal_string ~expected:"" result.stdout))
