module Dump = Lossless_dump

let equal_string, invalid_argument, raises =
  Test.(equal_string, invalid_argument, raises)

let scan, parse = Dump_support_test.(scan, parse)

let register it =
  it "should indent concrete expressions at the exact nesting limit" (fun () ->
      List.iter
        (fun parens ->
          let syntax =
            parse
              ("x = " ^ String.make parens '(' ^ "x" ^ String.make parens ')')
          in
          let depth = 2 + parens and start = 4 + parens in
          let dump = Dump.render ~max_depth:depth syntax in
          let last_row =
            match List.rev (String.split_on_char '\n' dump) with
            | "" :: row :: _ -> row
            | _ -> Test.fail "expected a complete final concrete row"
          in
          equal_string
            ~expected:
              (Printf.sprintf "%sbody/ident %d..%d"
                 (String.make (2 * depth) ' ')
                 start (start + 1))
            last_row;
          let max_bytes =
            String.length dump - String.length last_row - 1 + (2 * depth) - 1
          in
          raises ~expected:"output byte budget"
            ~matches:(function
              | Dump.Resource_exhausted Output_bytes -> true | _ -> false)
            (fun () -> ignore (Dump.render ~max_bytes syntax));
          raises ~expected:"nesting budget"
            ~matches:(function
              | Dump.Resource_exhausted Nesting -> true | _ -> false)
            (fun () -> ignore (Dump.render ~max_depth:(depth - 1) syntax)))
        [ 3; 29; 30; 31 ];
      invalid_argument (fun () ->
          ignore (Dump.render ~max_depth:(-1) (parse ""))));
  it "should spell control and non-ASCII bytes as escapes" (fun () ->
      equal_string
        ~expected:
          "agx-ir lossless v1\n\
           tree\n\
          \  root 0..13\n\
          \    comment/block_comment 0..13 \
           \"{-\\\"\\\\\\t\\r\\n\\x7f\\xc3\\xa9~-}\"\n\
           concrete unavailable\n"
        (Dump.render_tokens (scan "{-\"\\\t\r\n\x7fé~-}")));
  it "should recover each byte from the quoted token leaves" (fun () ->
      let source = String.init 256 Char.chr in
      let dump = Dump.render_tokens (scan source) in
      let recovered =
        String.split_on_char '\n' dump
        |> List.filter_map (fun row ->
               if String.starts_with ~prefix:"    " row then
                 let first = String.index row '"' + 1 in
                 let length = String.length row - first - 1 in
                 Some (Scanf.unescaped (String.sub row first length))
               else None)
        |> String.concat ""
      in
      equal_string ~expected:source recovered)
