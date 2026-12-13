let describe, assert_eq, fail = Test.(describe, assert_eq, fail)

let () =
  describe "unary" @@ fun it ->
  it "should reproduce each recorded checksum in both execution modes"
    (fun () ->
      (* For i > 0 the sample is 3i² + 5i - 5. Start at 3 and use
         successive differences, independently of the driver's helpers. *)
      let checksum rounds inputs =
        let sum = ref 0L and value = ref 3 in
        for i = 1 to inputs - 1 do
          sum := Int64.add !sum (Int64.of_int !value);
          value := !value + (6 * i) + 8
        done;
        Int64.mul (Int64.of_int rounds) !sum
      in
      let scopes =
        [ ("prepare", 128, 1); ("batch", 64, 4096); ("reuse", 512, 4096) ]
      in
      let expected =
        List.init 5 (fun i ->
            let first = i mod 2 = 1 in
            List.concat_map
              (fun (scope, rounds, inputs) ->
                List.map
                  (fun native ->
                    ( i + 1,
                      native,
                      scope,
                      rounds,
                      inputs,
                      checksum rounds inputs ))
                  [ first; not first ])
              scopes)
        |> List.concat
      in
      let lines =
        In_channel.with_open_bin "results.csv" In_channel.input_lines
      in
      let row line =
        match String.split_on_char ',' line with
        | [ pair; native; scope; iterations; inputs; _; _; _; sum ] ->
            ( int_of_string pair,
              bool_of_string native,
              scope,
              int_of_string iterations,
              int_of_string inputs,
              Int64.of_string sum )
        | _ -> fail "unexpected unary measurement row"
      in
      assert_eq ~expected (List.map row (List.tl lines)))
