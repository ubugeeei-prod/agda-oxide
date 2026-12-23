module Dump = Lossless_dump

let equal_string, invalid_argument, raises =
  Test.(equal_string, invalid_argument, raises)

let parse = Dump_support_test.parse

let () =
  Test.describe "syntax dump" @@ fun it ->
  it "should represent an empty source with an empty root" (fun () ->
      let syntax = parse "" in
      equal_string ~expected:"agx-ir lossless v1\ntree\n  root 0..0\nconcrete\n"
        (Dump.render ~max_depth:1 syntax);
      raises ~expected:"nesting budget"
        ~matches:(function
          | Dump.Resource_exhausted Nesting -> true | _ -> false)
        (fun () -> ignore (Dump.render ~max_depth:0 syntax)));
  it
    "should snapshot concrete shape with Unicode, trivia, and a syntax template"
    (fun () ->
      let source =
        "α : Set → Set\r\nα x = (λ y → y) x\t-- comment\r\nsyntax α x = ⟨ x ⟩\n"
      in
      let dump = Dump.render (parse source) in
      equal_string ~expected:dump (Dump.render (parse source));
      Snap.check ~file:".snap/syntax.snap"
        ~path:"agda-oxide/syntax/dump/.snap/syntax.snap" dump);
  it "should refuse an output limit one byte below a complete dump" (fun () ->
      let syntax = parse "x = \"a\\\\b\"\n" in
      let dump = Dump.render syntax in
      let size = String.length dump in
      equal_string ~expected:dump (Dump.render ~max_bytes:size syntax);
      List.iter
        (fun max_bytes ->
          raises ~expected:"output byte budget"
            ~matches:(function
              | Dump.Resource_exhausted Output_bytes -> true | _ -> false)
            (fun () -> ignore (Dump.render ~max_bytes syntax)))
        [ 0; 32; size - 1 ];
      invalid_argument (fun () -> ignore (Dump.render ~max_bytes:(-1) syntax)));
  Dump_rows_test.register it;
  Token_dump_test.register it;
  Concrete_dump_test.register it
