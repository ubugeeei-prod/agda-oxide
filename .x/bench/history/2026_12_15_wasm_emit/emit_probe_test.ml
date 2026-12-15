let describe, assert_eq, require = Test.(describe, assert_eq, require)

let () =
  describe "Wasm emission benchmark" @@ fun it ->
  it "should measure and save both string representations" (fun () ->
      Exec.with_directory (fun directory ->
          let result =
            Exec.run [ Sys.argv.(1); directory; "2"; Sys.argv.(2) ]
          in
          require (result.status = Exec.Exited 0) result.stderr;
          (match String.split_on_char ',' (String.trim result.stdout) with
          | [ count; iterations; seconds; bytes ] ->
              assert_eq ~expected:("2", "2") (count, iterations);
              require (float_of_string seconds >= 0.) "negative CPU time";
              require (float_of_string bytes > 0.) "no allocation measured"
          | _ -> Test.fail ("unexpected benchmark row: " ^ result.stdout));
          let read name = Exec.read_file (Filename.concat directory name) in
          let js = read "typed_formatting_js" in
          let owned = read "typed_formatting_owned" in
          require (js <> "" && owned <> "") "missing output";
          require (js <> owned) "identical outputs for both representations"))
