let describe, assert_eq, require = Test.(describe, assert_eq, require)

let () =
  describe "tail_calls" @@ fun it ->
  it "should match a running sum across sixteen complete cycles" (fun () ->
      let expected = Buffer.create 40960 in
      for _ = 1 to 16 do
        let sum = ref 0 in
        for i = 1 to 256 do
          sum := !sum + i;
          Printf.bprintf expected "%d,%d\n" i !sum
        done
      done;
      List.iter
        (fun args ->
          let result = Exec.run (Sys.argv.(1) :: args) in
          require (result.status = Exec.Exited 0) result.stderr;
          assert_eq ~expected:(Buffer.contents expected) result.stdout)
        [
          [ "--check" ];
          [ "--partial"; "--check" ];
          [ "--seed"; "--check" ];
          [ "--resume"; "--check" ];
          [ "--wrapped"; "--check" ];
          [ "--chain"; "--check" ];
          [ "--recursive-seed"; "--check" ];
          [ "--nested"; "--check" ];
          [ "--guarded"; "--check" ];
          [ "--primitive"; "--check" ];
          [ "--second-order"; "--check" ];
          [ "--older"; "--check" ];
          [ "--recent"; "--check" ];
          [ "--fixed"; "--check" ];
          [ "--changing"; "--check" ];
        ]);
  it "should sum the same terms in opposite orders" (fun () ->
      let expected = Buffer.create 49152 in
      for _ = 1 to 16 do
        let sum = ref 0 in
        for i = 1 to 256 do
          sum := !sum + i;
          Printf.bprintf expected "%d,%d\n" i (i * !sum)
        done
      done;
      List.iter
        (fun mode ->
          let result = Exec.run [ Sys.argv.(1); mode; "--check" ] in
          require (result.status = Exec.Exited 0) result.stderr;
          assert_eq ~expected:(Buffer.contents expected) result.stdout)
        [ "--runtime-stride"; "--decreasing" ]);
  let rows file =
    In_channel.with_open_bin file In_channel.input_lines
    |> List.tl
    |> List.map (String.split_on_char ',')
  in
  it "should cover both backends and preparations in each timed pair" (fun () ->
      let observed =
        List.map
          (function
            | [ pair; backend; fresh; size; _; _ ] ->
                let native = bool_of_string backend in
                assert_eq ~expected:native (int_of_string size > 0);
                (int_of_string pair, native, bool_of_string fresh)
            | _ -> Test.fail "unexpected runtime row")
          (rows "runtime.csv")
      in
      let expected =
        List.init 20 (fun i -> (1 + (i / 4), i mod 4 >= 2, i mod 2 = 1))
      in
      assert_eq ~expected (List.sort Stdlib.compare observed));
  it "should compare five samples per nonrecursive control" (fun () ->
      let expected =
        List.init 40 (fun i -> (i >= 20, i mod 20 >= 10, i mod 10 >= 5))
      in
      List.iter
        (fun file ->
          let observed =
            List.map
              (function
                | [ native; reuse; batch; _; _ ] ->
                    ( bool_of_string native,
                      bool_of_string reuse,
                      bool_of_string batch )
                | _ -> Test.fail "unexpected control row")
              (rows file)
          in
          assert_eq ~expected (List.sort Stdlib.compare observed))
        [ "before.csv"; "after.csv" ])
