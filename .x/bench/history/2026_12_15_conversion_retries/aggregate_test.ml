let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "conversion intervals" @@ fun it ->
  let lines name = In_channel.with_open_bin name In_channel.input_lines in
  it "should charge a parent once even when a child starts at the same step"
    (fun () ->
      let rows = lines "nested.csv" in
      assert_eq ~expected:"1,512,inspect,all,4,2,10,8" (List.nth rows 1));
  it "should charge adjacent children when their parent fails the filter"
    (fun () ->
      let rows = lines "nested.csv" in
      assert_eq ~expected:"1,512,inspect,owner,3,3,10,5" (List.nth rows 6));
  let disjoint name read =
    let ranges =
      List.map
        (fun line -> read (String.split_on_char ',' line))
        (List.tl (lines name))
      |> List.sort compare
    in
    let sum, _ =
      List.fold_left
        (fun (sum, last) (start, stop) ->
          assert_eq ~expected:true (start >= last && stop > start);
          (sum + stop - start, stop))
        (0, 0) ranges
    in
    (List.length ranges, sum)
  in
  it "should account for the recorded inspection and read steps" (fun () ->
      let rows =
        disjoint "inspections.csv" (function
          | [ _; start; steps; _; "1"; "inspect" ] ->
              let start = int_of_string start in
              (start, start + int_of_string steps)
          | _ -> Test.fail "invalid completed inspection")
      in
      assert_eq ~expected:(32, 19_374_208 + 398) rows);
  it "should keep the repeated intervals disjoint" (fun () ->
      let rows =
        disjoint "duplicates.csv" (function
          | steps :: _ :: start :: stop :: "2" :: _ ->
              let start = int_of_string start and stop = int_of_string stop in
              assert_eq ~expected:(stop - start) (int_of_string steps);
              (start, stop)
          | _ -> Test.fail "invalid duplicate")
      in
      assert_eq ~expected:(23, 1_755_016) rows)
