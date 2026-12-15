let describe, assert_eq = Test.(describe, assert_eq)
let require, contains = Test.(require, contains)
let executable = Filename.concat (Sys.getcwd ()) "x.exe"

let () =
  describe "test_run" @@ fun it ->
  it "should report a missing receipt without creating a run" (fun () ->
      Exec.with_directory (fun root ->
          Exec.in_directory root (fun () ->
              Exec.write_file "dune-workspace" "";
              let result = Exec.run [ executable; "test"; "--status" ] in
              assert_eq ~expected:(Exec.Exited 1) result.status;
              require
                (contains result.stderr "no background test run")
                result.stderr;
              require (not (Sys.file_exists ".tools")) "observer created state")));
  it "should keep a bounded UTF-8 tail when a failure fills the status window"
    (fun () ->
      Exec.with_directory (fun root ->
          Exec.in_directory root (fun () ->
              Exec.write_file "dune-workspace" "";
              let directory = ".tools/test_runs/run_long" in
              Exec.make_directories directory;
              Exec.write_file (Filename.concat directory "exit") "37";
              let log = Filename.concat directory "progress.log" in
              List.iter
                (fun ending ->
                  Exec.write_file log
                    (String.concat "" (List.init 4500 (fun _ -> "λ"))
                    ^ "last detail" ^ ending);
                  let result =
                    Exec.run [ executable; "test"; "--status"; "run_long" ]
                  in
                  assert_eq ~expected:(Exec.Exited 37) result.status;
                  require
                    (String.is_valid_utf_8 result.stdout)
                    "invalid status text";
                  require
                    (String.length result.stdout < 8400)
                    "unbounded status text";
                  require
                    (contains result.stdout "last detail")
                    "lost the only diagnostic")
                [ "\n"; "" ])))
