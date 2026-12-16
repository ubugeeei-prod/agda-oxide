module Session = Lsp_session

let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "LSP session benchmark" @@ fun it ->
  it "should type one scalar at a time and count UTF-16 columns" (fun () ->
      let source = "A\r\nλ≡𝔸" in
      assert_eq
        ~expected:[ "A"; "\r"; "\n"; "λ"; "≡"; "𝔸" ]
        (Session.characters source);
      assert_eq ~expected:(1, 4) (Session.end_position source);
      assert_eq ~expected:(2, 0) (Session.end_position (source ^ "\n")));
  it "should report milliseconds and detail percentiles per metric" (fun () ->
      let row metric sample ms detail : Session.row =
        { metric; sample; wall_ns = Int64.of_int (ms * 1_000_000); detail }
      in
      let rows =
        [
          row "startup" 1 7 0;
          row "hover" 1 5 1;
          row "hover" 2 1 2;
          row "hover" 3 3 8;
        ]
      in
      assert_eq
        ~expected:
          [ "hover,3,3.000,5.000,5.000,2"; "startup,1,7.000,7.000,7.000,0" ]
        (Session.summarize rows))
