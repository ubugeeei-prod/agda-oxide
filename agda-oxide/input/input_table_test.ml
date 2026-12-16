let describe, require, assert_eq = Test.(describe, require, assert_eq)

let () =
  describe "input table" @@ fun it ->
  it "should decode complete UTF-8 fields without record markers" (fun () ->
      let check text =
        require (String.is_valid_utf_8 text) "invalid UTF-8 in an input field";
        require
          (not (String.contains text '\x1e' || String.contains text '\x1f'))
          "record marker in an input field"
      in
      List.iter
        (fun (key, candidates) ->
          check key;
          List.iter check candidates;
          match candidates with
          | first :: _ -> assert_eq ~expected:(Some first) (Input.first key)
          | [] -> Test.fail ("missing translation for " ^ key))
        (Input.entries ()))
