let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "candidate limits" @@ fun it ->
  it "should bound the number of distinct proposals" (fun () ->
      let text = "data B : Set where\n  base : B\nf : B → B\nf x = ?" in
      let source = Source.of_string text in
      let offset = String.length text - 1 in
      let search max_candidates =
        let limits = { Synth.default_limits with max_candidates } in
        match Fill.run ~limits ~check:(Fill.checker ()) source ~offset with
        | Error diagnostic -> Test.fail diagnostic.message
        | Ok result ->
            ( result.proposed,
              List.map (fun (f : Fill.fill) -> f.replacement) result.fills
              |> List.sort String.compare )
      in
      assert_eq ~expected:(0, []) (search 0);
      assert_eq ~expected:(1, [ "x" ]) (search 1);
      assert_eq ~expected:(2, [ "base"; "x" ]) (search 2))
