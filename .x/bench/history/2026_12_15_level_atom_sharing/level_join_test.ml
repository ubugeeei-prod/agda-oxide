let describe, assert_eq, require = Test.(describe, assert_eq, require)

let () =
  describe "level join benchmark" @@ fun it ->
  it "should preserve each scenario's result and charged work" (fun () ->
      List.iter
        (fun (scenario, steps) ->
          let result = Exec.run [ Sys.argv.(1); scenario; "2" ] in
          require (result.status = Exec.Exited 0) result.stderr;
          match String.split_on_char ',' (String.trim result.stdout) with
          | [ name; iterations; _; _; charged ] ->
              assert_eq ~expected:(scenario, 2, steps)
                (name, int_of_string iterations, int_of_string charged)
          | _ -> Test.fail ("unexpected benchmark row: " ^ result.stdout))
        [ ("dominated", 1056); ("distinct", 64); ("singleton", 4) ])
