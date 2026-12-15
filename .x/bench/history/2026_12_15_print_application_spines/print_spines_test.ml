let describe, assert_eq, require = Test.(describe, assert_eq, require)

let () =
  describe "print spines benchmark" @@ fun it ->
  it "should render the expected bytes for every measured workload" (fun () ->
      List.iter
        (fun (scenario, expected_bytes) ->
          let result = Exec.run [ Sys.argv.(1); scenario; "2" ] in
          require (result.status = Exec.Exited 0) result.stderr;
          match String.split_on_char ',' (String.trim result.stdout) with
          | [ name; iterations; _; _; bytes ] ->
              assert_eq
                ~expected:(scenario, 2, expected_bytes)
                (name, int_of_string iterations, int_of_string bytes)
          | _ -> Test.fail ("unexpected benchmark row: " ^ result.stdout))
        [ ("plain", 433); ("mixfix", 193); ("path", 193); ("leaf", 3) ])
