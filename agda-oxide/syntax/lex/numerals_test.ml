let describe, assert_eq, equal_int, equal_string =
  Test.(describe, assert_eq, equal_int, equal_string)

let scan = Lex_fixture_test.scan

let () =
  describe "numerals" @@ fun it ->
  it "should require decimal digits on both sides of an exponent marker"
    (fun () ->
      List.iter
        (fun s ->
          let tokens = scan s in
          assert_eq ~expected:Lex.Exponent (Lex.kind tokens 0);
          equal_string ~expected:s (Lex.text tokens 0);
          equal_int ~expected:(-1) (Lex.natural tokens 0))
        [ "50e3"; "-1E3"; "0e+12"; "001E-20"; "-09e+0"; "9E09"; "0e-0" ];
      List.iter
        (fun s ->
          let tokens = scan s in
          assert_eq ~expected:Lex.Name (Lex.kind tokens 0);
          equal_string ~expected:s (Lex.text tokens 0))
        [
          "e3"; "1e"; "1e-"; "1E+"; "1E++1"; "3e12m"; "+5e3"; "0x1e-2"; "0b10e3";
        ]);
  it "should keep the sign, point and exponent in a lossless fraction"
    (fun () ->
      let tokens = scan "(-9.0E-9)" in
      equal_int ~expected:5 (Lex.count tokens);
      assert_eq ~expected:Lex.Left_paren (Lex.kind tokens 0);
      assert_eq ~expected:Lex.Negative (Lex.kind tokens 1);
      equal_int ~expected:9 (Lex.natural tokens 1);
      equal_string ~expected:"-9" (Lex.text tokens 1);
      assert_eq ~expected:Lex.Dot (Lex.kind tokens 2);
      assert_eq ~expected:Lex.Exponent (Lex.kind tokens 3);
      equal_string ~expected:"0E-9" (Lex.text tokens 3);
      equal_int ~expected:(-1) (Lex.natural tokens 3);
      assert_eq ~expected:Lex.Right_paren (Lex.kind tokens 4));
  it "should read natural magnitudes without changing their spellings"
    (fun () ->
      List.iter
        (fun (spelling, expected) ->
          let tokens = scan spelling in
          equal_int ~expected:1 (Lex.significant_count tokens);
          equal_int ~expected (Lex.natural tokens 0);
          equal_string ~expected:spelling (Lex.text tokens 0))
        [
          ("000", 0);
          ("1_024", 1024);
          ("0b11_01", 13);
          ("0xDE_AD", 57005);
          ("0xE9", 233);
          ("0x1e2", 482);
          (Int.to_string max_int, max_int);
          (Printf.sprintf "0x%x" max_int, max_int);
          ("0b" ^ String.make (Sys.int_size - 1) '1', max_int);
          (Int64.to_string (Int64.succ (Int64.of_int max_int)), -1);
          (Int.to_string max_int ^ "0", -1);
          ("0x" ^ String.make 32 'f', -1);
          ("0b1" ^ String.make (Sys.int_size - 1) '0', -1);
        ]);
  it "should leave malformed radix words available as names" (fun () ->
      List.iter
        (fun spelling ->
          let tokens = scan spelling in
          assert_eq ~expected:Lex.Name (Lex.kind tokens 0))
        [ "10th"; "0b102"; "0x"; "f_0xAg"; "0x:"; "0xG"; "1x2"; "0a1" ])
