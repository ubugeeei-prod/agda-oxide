let describe, assert_eq, equal_int = Test.(describe, assert_eq, equal_int)
let raises, fail, invalid_argument = Test.(raises, fail, invalid_argument)

let () =
  describe "sexp" @@ fun it ->
  let failed message run =
    raises ~expected:("the error " ^ message)
      ~matches:(function
        | Sexp.Error { message = found; _ } -> found = message | _ -> false)
      (fun () -> ignore (run ()))
  in
  it "should ensure that atoms and groups are read in order" (fun () ->
      assert_eq ~expected:(Sexp.Atom "abc") (Sexp.parse "abc");
      assert_eq ~expected:(Sexp.Group []) (Sexp.parse "()");
      assert_eq
        ~expected:
          (Sexp.Group
             [
               Sexp.Atom "library";
               Sexp.Group [ Sexp.Atom "name"; Sexp.Atom "x" ];
               Sexp.Group
                 [ Sexp.Atom "libraries"; Sexp.Atom "a"; Sexp.Atom "b" ];
             ])
        (Sexp.parse "(library (name x) (libraries a b))");
      (* Parentheses end atoms. *)
      assert_eq
        ~expected:
          (Sexp.Group
             [ Sexp.Atom "a"; Sexp.Group [ Sexp.Atom "b" ]; Sexp.Atom "c" ])
        (Sexp.parse "(a(b)c)"));
  it "should ensure that quoted atoms keep their bytes" (fun () ->
      assert_eq ~expected:(Sexp.Atom "a b") (Sexp.parse {|"a b"|});
      assert_eq ~expected:(Sexp.Atom "(x) ; y") (Sexp.parse {|"(x) ; y"|});
      assert_eq ~expected:(Sexp.Atom {|say "hi"|}) (Sexp.parse {|"say \"hi\""|});
      assert_eq ~expected:(Sexp.Atom {|a\b|}) (Sexp.parse {|"a\\b"|});
      assert_eq ~expected:(Sexp.Atom "") (Sexp.parse {|""|});
      (* A quote ends a bare atom. *)
      assert_eq
        ~expected:(Sexp.Group [ Sexp.Atom "a"; Sexp.Atom "b"; Sexp.Atom "c" ])
        (Sexp.parse {|(a"b"c)|}));
  it "should ensure that whitespace and comments separate values" (fun () ->
      assert_eq
        ~expected:(Sexp.Group [ Sexp.Atom "a"; Sexp.Atom "b" ])
        (Sexp.parse " \t\n( a ; the rest ) is ignored\n b )\r\n");
      assert_eq ~expected:(Sexp.Atom "x") (Sexp.parse "; leading\nx ; trailing");
      assert_eq ~expected:[] (Sexp.parse_many "");
      assert_eq ~expected:[] (Sexp.parse_many "; only a comment"));
  it "should ensure that a file is a sequence of values" (fun () ->
      assert_eq
        ~expected:
          [
            Sexp.Group [ Sexp.Atom "a" ];
            Sexp.Atom "b";
            Sexp.Group [ Sexp.Atom "c"; Sexp.Atom "d" ];
          ]
        (Sexp.parse_many "(a) b\n(c d)");
      failed "more than one value" (fun () -> Sexp.parse "a b");
      failed "no value" (fun () -> Sexp.parse " ; nothing\n"));
  it "should ensure that malformed input is an error at its position" (fun () ->
      let failed_at position run =
        raises
          ~expected:(Printf.sprintf "an error at %d" position)
          ~matches:(function
            | Sexp.Error { position = found; _ } -> found = position
            | _ -> false)
          (fun () -> ignore (run ()))
      in
      failed "unexpected closing parenthesis" (fun () -> Sexp.parse ")");
      failed_at 3 (fun () -> Sexp.parse "(a))");
      failed "unclosed group" (fun () -> Sexp.parse "(a (b)");
      (* The innermost unclosed group is reported. *)
      failed_at 3 (fun () -> Sexp.parse "(a (b");
      failed "unterminated quoted atom" (fun () -> Sexp.parse {|(a "b)|});
      failed_at 3 (fun () -> Sexp.parse {|(a "b)|});
      failed "incomplete escape" (fun () -> Sexp.parse {|"a\|}));
  it "should reject negative limits before reading any input" (fun () ->
      List.iter
        (fun limit ->
          invalid_argument (fun () ->
              ignore (Sexp.parse ~max_depth:limit "(())"));
          invalid_argument (fun () ->
              ignore (Sexp.parse_many ~max_values:limit "a b c"));
          invalid_argument (fun () -> ignore (Sexp.parse ~max_values:limit ")"));
          invalid_argument (fun () ->
              ignore (Sexp.parse_many ~max_depth:limit "")))
        [ -1; min_int ]);
  it "should ensure that nesting and size are bounded" (fun () ->
      let exhausted run =
        raises ~expected:"resource exhaustion"
          ~matches:(function Sexp.Resource_exhausted -> true | _ -> false)
          (fun () -> ignore (run ()))
      in
      let nested depth = String.make depth '(' ^ String.make depth ')' in
      assert_eq ~expected:[] (Sexp.parse_many ~max_values:0 "; empty");
      assert_eq ~expected:(Sexp.Atom "a") (Sexp.parse ~max_depth:0 "a");
      ignore (Sexp.parse ~max_depth:3 (nested 3));
      exhausted (fun () -> Sexp.parse ~max_depth:3 (nested 4));
      ignore (Sexp.parse ~max_values:3 "(a b)");
      exhausted (fun () -> Sexp.parse ~max_values:3 "(a b c)");
      (* Closing a group gives its depth back to the groups after it. *)
      ignore (Sexp.parse_many ~max_depth:1 "(a) (b) (c)");
      exhausted (fun () -> Sexp.parse_many ~max_depth:1 "(a) ((b))");
      (* Quoted atoms are values too. *)
      exhausted (fun () -> Sexp.parse ~max_values:2 {|("a" "b")|});
      (* The documented defaults: 256 levels and one million values. *)
      ignore (Sexp.parse (nested 256));
      exhausted (fun () -> Sexp.parse (nested 257));
      let values count =
        "(" ^ String.concat " " (List.init (count - 1) (fun _ -> "a")) ^ ")"
      in
      ignore (Sexp.parse (values 1_000_000));
      exhausted (fun () -> Sexp.parse (values 1_000_001));
      (* Depth is not recursion: far deeper than any call stack would allow. *)
      let deep = 200_000 in
      let rec depth_of count = function
        | Sexp.Group [ inner ] -> depth_of (count + 1) inner
        | Sexp.Group [] -> count + 1
        | _ -> fail "unexpected shape"
      in
      equal_int ~expected:deep
        (depth_of 0 (Sexp.parse ~max_depth:deep (nested deep))));
  it "should ensure that the limits refuse exactly what goes past them"
    (fun () ->
      (* sexp.agda proves Exact.read-within and Exact.read-beyond: a written
         sequence is read back when its nesting and count fit, and exhausted,
         never malformed, when either does not. *)
      let rec values_of_size size =
        if size = 1 then [ Sexp.Atom "a"; Sexp.Group [] ]
        else List.map (fun forest -> Sexp.Group forest) (forests (size - 1))
      and forests size =
        if size = 0 then [ [] ]
        else
          List.init size (fun index -> index + 1)
          |> List.concat_map (fun first ->
                 values_of_size first
                 |> List.concat_map (fun value ->
                        List.map
                          (fun rest -> value :: rest)
                          (forests (size - first))))
      in
      let rec write = function
        | Sexp.Atom atom -> atom
        | Sexp.Group values ->
            "(" ^ String.concat " " (List.map write values) ^ ")"
      in
      let rec depth = function
        | Sexp.Atom _ -> 0
        | Sexp.Group values -> 1 + nesting values
      and nesting values =
        List.fold_left (fun m v -> max m (depth v)) 0 values
      in
      let rec size = function
        | Sexp.Atom _ -> 1
        | Sexp.Group values -> 1 + count values
      and count values = List.fold_left (fun n v -> n + size v) 0 values in
      List.concat_map forests [ 1; 2; 3; 4; 5 ]
      |> List.filter (fun forest -> List.length forest <= 2)
      |> List.iter (fun forest ->
             let text = String.concat " " (List.map write forest) in
             for max_depth = 0 to 4 do
               for max_values = 0 to 6 do
                 let fits =
                   nesting forest <= max_depth && count forest <= max_values
                 in
                 match Sexp.parse_many ~max_depth ~max_values text with
                 | values ->
                     if not fits then fail ("read past a limit: " ^ text);
                     assert_eq ~expected:forest values
                 | exception Sexp.Resource_exhausted ->
                     if fits then fail ("refused within the limits: " ^ text)
               done
             done));
  it "should ensure that every byte string is the atom of its quoted form"
    (fun () ->
      (* sexp.agda proves read-quoted, unterminated-body, and incomplete-body
         for a writer that escapes only quotes and backslashes. *)
      let alphabet = [ 'a'; '"'; '\\'; ' '; '('; ';' ] in
      let rec strings length =
        if length = 0 then [ "" ]
        else
          strings (length - 1)
          |> List.concat_map (fun rest ->
                 List.map (fun byte -> String.make 1 byte ^ rest) alphabet)
      in
      let escape = function
        | ('"' | '\\') as byte -> "\\" ^ String.make 1 byte
        | byte -> String.make 1 byte
      in
      List.concat_map strings [ 0; 1; 2; 3 ]
      |> List.iter (fun text ->
             let opened =
               "\""
               ^ String.concat ""
                   (List.map escape (List.of_seq (String.to_seq text)))
             in
             assert_eq ~expected:(Sexp.Atom text) (Sexp.parse (opened ^ "\""));
             (* The reader stops at the closing quote. *)
             assert_eq
               ~expected:[ Sexp.Atom text; Sexp.Atom "b" ]
               (Sexp.parse_many (opened ^ "\"b"));
             failed "unterminated quoted atom" (fun () -> Sexp.parse opened);
             failed "incomplete escape" (fun () -> Sexp.parse (opened ^ "\\"))))
