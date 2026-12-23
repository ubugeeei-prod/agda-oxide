let describe, assert_eq = Test.(describe, assert_eq)
let require, equal_int, equal_string = Test.(require, equal_int, equal_string)
let raises = Test.raises
let self = Exec.absolute Sys.executable_name

let child () =
  match Array.to_list Sys.argv with
  | _ :: "--echo" :: arguments ->
      print_string (In_channel.input_all stdin);
      List.iter (fun argument -> print_string ("[" ^ argument ^ "]")) arguments;
      prerr_string "separate error";
      exit 0
  | [ _; "--exit" ] -> exit 17
  | [ _; "--wait" ] ->
      ignore (Unix.select [] [] [] 5.);
      exit 0
  | [ _; "--notify"; path ] ->
      Exec.write_file path (string_of_int (Unix.getpid ()));
      print_endline "ready";
      Unix.sleepf 5.;
      exit 0
  | [ _; "--large" ] ->
      print_string (String.make 65536 'x');
      prerr_string (String.make 65536 'y');
      exit 0
  | [ _; "--progress"; marker ] ->
      print_endline "ready";
      while not (Sys.file_exists marker) do
        ignore (Unix.select [] [] [] 0.005)
      done;
      print_endline "finished";
      exit 0
  | _ -> ()

let () =
  child ();
  describe "exec" @@ fun it ->
  it "should ensure that argument vectors are literal" (fun () ->
      let arguments = [ "two words"; "$(exit 1)"; "'quoted'"; "line\nbreak" ] in
      let result =
        Exec.run ~input:"input\000" (self :: "--echo" :: arguments)
      in
      assert_eq ~expected:(Exec.Exited 0) result.status;
      equal_string
        ~expected:
          ("input\000"
          ^ String.concat "" (List.map (fun s -> "[" ^ s ^ "]") arguments))
        result.stdout;
      equal_string ~expected:"separate error" result.stderr);
  it "should ensure that statuses remain distinct" (fun () ->
      assert_eq ~expected:(Exec.Exited 17) (Exec.run [ self; "--exit" ]).status;
      assert_eq ~expected:Exec.Timed_out
        (Exec.run ~timeout:0.02 [ self; "--wait" ]).status);
  it "should ensure that large output is bounded" (fun () ->
      let result = Exec.run ~max_output:65536 [ self; "--large" ] in
      equal_int ~expected:65536 (String.length result.stdout);
      equal_int ~expected:65536 (String.length result.stderr);
      raises ~expected:"bounded capture"
        ~matches:(function Failure _ -> true | _ -> false)
        (fun () -> ignore (Exec.run ~max_output:16 [ self; "--large" ]));
      raises ~expected:"bounded streaming capture"
        ~matches:(function Failure _ -> true | _ -> false)
        (fun () ->
          ignore
            (Exec.run ~max_output:65535
               ~on_output:(fun _ _ -> ())
               [ self; "--large" ])));
  it "should reap the child if a progress callback raises" (fun () ->
      Exec.with_directory (fun directory ->
          let path = Filename.concat directory "pid" in
          raises ~expected:"callback failure" ~matches:(( = ) Exit) (fun () ->
              ignore
                (Exec.run
                   ~on_output:(fun _ _ -> raise Exit)
                   [ self; "--notify"; path ]));
          let pid = int_of_string (Exec.read_file path) in
          raises ~expected:"child already reaped"
            ~matches:(function
              | Unix.Unix_error (Unix.ECHILD, _, _) -> true | _ -> false)
            (fun () -> ignore (Unix.waitpid [ Unix.WNOHANG ] pid))));
  it "should ensure that private cleanup preserves linked files" (fun () ->
      Exec.with_directory (fun outside ->
          let retained = Filename.concat outside "retained" in
          Out_channel.with_open_bin retained (fun channel ->
              output_string channel "owned");
          let removed = ref "" in
          raises ~expected:"original failure"
            ~matches:(function Not_found -> true | _ -> false)
            (fun () ->
              Exec.with_directory (fun temporary ->
                  removed := temporary;
                  Unix.symlink outside (Filename.concat temporary "link");
                  raise Not_found));
          require
            (not (Sys.file_exists !removed))
            "temporary directory survived";
          require (Sys.file_exists retained) "cleanup followed a symbolic link"));
  it "should deliver progress before the child finishes" (fun () ->
      Exec.with_directory (fun directory ->
          let marker = Filename.concat directory "continue" in
          let chunks = Buffer.create 32 in
          let result =
            Exec.run ~timeout:2.
              ~on_output:(fun stream bytes ->
                if stream = Exec.Stdout then (
                  Buffer.add_string chunks bytes;
                  if Test.contains (Buffer.contents chunks) "ready" then
                    Out_channel.with_open_bin marker (fun _ -> ())))
              [ self; "--progress"; marker ]
          in
          assert_eq ~expected:(Exec.Exited 0) result.status;
          assert_eq ~show:Fun.id ~expected:"ready\nfinished\n" result.stdout;
          assert_eq ~show:Fun.id ~expected:result.stdout
            (Buffer.contents chunks)));
  it "should preserve separate streams and exit statuses while streaming"
    (fun () ->
      let stdout = Buffer.create 32 and stderr = Buffer.create 32 in
      let result =
        Exec.run
          ~on_output:(fun stream bytes ->
            Buffer.add_string
              (if stream = Exec.Stdout then stdout else stderr)
              bytes)
          [ self; "--echo" ]
      in
      assert_eq ~show:Fun.id ~expected:result.stdout (Buffer.contents stdout);
      assert_eq ~show:Fun.id ~expected:result.stderr (Buffer.contents stderr);
      let result = Exec.run ~on_output:(fun _ _ -> ()) [ self; "--exit" ] in
      assert_eq ~expected:(Exec.Exited 17) result.status);
  it "should replace named variables in the inherited environment" (fun () ->
      let replaced entry =
        List.exists
          (fun prefix -> String.starts_with ~prefix entry)
          [ "PATH="; "HOME=" ]
      in
      let inherited =
        Array.to_list (Unix.environment ())
        |> List.filter (fun entry -> not (replaced entry))
      in
      assert_eq
        ~expected:("PATH=/replaced" :: inherited)
        (Array.to_list
           (Exec.environment_with
              [ ("PATH", Some "/replaced"); ("HOME", None) ])));
  it "should restore the working directory after an action raises" (fun () ->
      let previous = Sys.getcwd () in
      Exec.with_directory (fun directory ->
          let inside =
            Exec.in_directory directory (fun () -> Unix.realpath ".")
          in
          assert_eq ~show:Fun.id ~expected:(Unix.realpath directory) inside;
          raises ~expected:"Exit" ~matches:(( = ) Exit) (fun () ->
              Exec.in_directory directory (fun () -> raise Exit));
          assert_eq ~show:Fun.id ~expected:previous (Sys.getcwd ())));
  it "should join only relative paths to the working directory" (fun () ->
      assert_eq ~show:Fun.id ~expected:"/bin/sh" (Exec.absolute "/bin/sh");
      assert_eq ~show:Fun.id
        ~expected:(Filename.concat (Sys.getcwd ()) "tool")
        (Exec.absolute "tool"));
  it "should separate a directory's contents from its longer siblings"
    (fun () ->
      List.iter
        (fun (expected, directory, path) ->
          assert_eq ~expected (Exec.within ~directory path))
        [
          (true, "src", "src");
          (true, "src", "src/A.agda");
          (true, "lib/test", "lib/test/a/b.ml");
          (false, "src", "src2/A.agda");
          (false, "src/A", "src");
          (false, "src", "other/src/A.agda");
          (false, ".", "src");
        ])
