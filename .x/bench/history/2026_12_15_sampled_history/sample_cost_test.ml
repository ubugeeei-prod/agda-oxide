let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "sample accounting fixture" @@ fun it ->
  it "should recover the same net offer with fewer observations" (fun () ->
      let counts line =
        match String.split_on_char ',' line with
        | [ stride; reached; probes; net; _ ] ->
            List.map int_of_string [ stride; reached; probes; net ]
        | _ -> Test.fail "invalid accounting row"
      in
      let lines =
        In_channel.with_open_bin "accounting.csv" In_channel.input_lines
      in
      assert_eq
        ~expected:
          [
            [ 1; 33554432; 33554432; 8372224 ];
            [ 256; 33554432; 131072; 8372224 ];
          ]
        (List.map counts lines))
