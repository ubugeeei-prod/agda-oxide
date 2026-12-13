let describe, assert_eq, equal_int = Test.(describe, assert_eq, equal_int)
let raises, fail = Test.(raises, fail)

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
  it "should ensure that nesting and size are bounded" (fun () ->
      let exhausted run =
        raises ~expected:"resource exhaustion"
          ~matches:(function Sexp.Resource_exhausted -> true | _ -> false)
          (fun () -> ignore (run ()))
      in
      let nested depth = String.make depth '(' ^ String.make depth ')' in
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
        (depth_of 0 (Sexp.parse ~max_depth:deep (nested deep))))
