let describe, require, equal_int = Test.(describe, require, equal_int)
let raises, invalid_argument, failf = Test.(raises, invalid_argument, failf)

let () =
  describe "index" @@ fun it ->
  let create text = Index.create (Source.of_string text) in

  let rejected message exercise =
    raises ~expected:message
      ~matches:(function
        | Invalid_argument actual -> String.equal actual message | _ -> false)
      exercise
  in

  let exhausted exercise =
    raises ~expected:"Index.Resource_exhausted"
      ~matches:(function Index.Resource_exhausted -> true | _ -> false)
      exercise
  in

  let at index offset =
    let point = Index.position index ~offset in
    (point.#line, point.#character)
  in
  it "should ensure that positions cover Unicode, CRLF, and empty lines"
    (fun () ->
      let index = create "aλ😀\r\nβ\n" in
      equal_int ~expected:3 (Index.lines index);
      List.iter
        (fun (offset, line, character) ->
          let actual = Index.position index ~offset in
          equal_int ~expected:line actual.#line;
          equal_int ~expected:character actual.#character)
        [
          (0, 0, 0);
          (1, 0, 1);
          (2, 0, 1);
          (3, 0, 2);
          (7, 0, 4);
          (8, 0, 4);
          (9, 1, 0);
          (11, 1, 1);
          (12, 2, 0);
        ];
      equal_int ~expected:7 (Index.byte_offset index ~line:0 ~character:4);
      invalid_argument (fun () ->
          ignore (Index.byte_offset index ~line:0 ~character:3));
      invalid_argument (fun () ->
          ignore (Index.byte_offset index ~line:1 ~character:2)));
  it "should ensure that checkpoints round-trip at every byte alignment"
    (fun () ->
      for prefix = 0 to 127 do
        let text = String.make prefix 'x' ^ "λ😀\r\nβ" in
        let index = create text in
        List.iter
          (fun (offset, line, character) ->
            let point = Index.position index ~offset in
            equal_int ~expected:line point.#line;
            equal_int ~expected:character point.#character;
            equal_int ~expected:offset
              (Index.byte_offset index ~line ~character))
          [
            (prefix, 0, prefix);
            (prefix + 2, 0, prefix + 1);
            (prefix + 6, 0, prefix + 3);
            (prefix + 8, 1, 0);
            (prefix + 10, 1, 1);
          ];
        let inside = Index.position index ~offset:(prefix + 1) in
        equal_int ~expected:prefix inside.#character;
        let ending = Index.position index ~offset:(prefix + 7) in
        equal_int ~expected:0 ending.#line;
        equal_int ~expected:(prefix + 3) ending.#character
      done);
  it "should round-trip scalar boundaries and recover each malformed byte"
    (fun () ->
      let check text =
        let size = String.length text in
        let source = Source.of_string text in
        let index = Index.create source in
        let rec walk offset line character =
          let prefix character =
            Index.byte_offset_prefix source ~max_bytes:size ~line ~character
          in
          Test.assert_eq ~expected:(line, character) (at index offset);
          equal_int ~expected:offset (Index.byte_offset index ~line ~character);
          equal_int ~expected:offset
            (Index.byte_offset_clamped index ~line ~character);
          Test.assert_eq ~expected:(Some offset) (prefix character);
          if offset = size then
            equal_int ~expected:(line + 1) (Index.lines index)
          else
            match text.[offset] with
            | '\r' when offset + 1 < size && text.[offset + 1] = '\n' ->
                Test.assert_eq ~expected:(line, character)
                  (at index (offset + 1));
                walk (offset + 2) (line + 1) 0
            | '\r' | '\n' -> walk (offset + 1) (line + 1) 0
            | _ ->
                let decoded = String.get_utf_8_uchar text offset in
                (* A failed standard decode can consume several bytes. *)
                if not (Uchar.utf_decode_is_valid decoded) then
                  walk (offset + 1) line (character + 1)
                else
                  let width = Uchar.utf_decode_length decoded in
                  let units =
                    Uchar.utf_16_byte_length (Uchar.utf_decode_uchar decoded)
                    / 2
                  in
                  for byte = offset + 1 to offset + width - 1 do
                    Test.assert_eq ~expected:(line, character) (at index byte)
                  done;
                  if units = 2 then (
                    let split = character + 1 in
                    invalid_argument (fun () ->
                        ignore (Index.byte_offset index ~line ~character:split));
                    invalid_argument (fun () ->
                        ignore
                          (Index.byte_offset_clamped index ~line
                             ~character:split));
                    invalid_argument (fun () -> ignore (prefix split)));
                  walk (offset + width) line (character + units)
        in
        walk 0 0 0
      in
      let random = Random.State.make [| 0x16; 0x64 |] in
      let pieces = [| "a"; "λ"; "😀"; "\n"; "\t"; "β" |] in
      for _ = 1 to 1000 do
        let text =
          List.init (Random.State.int random 128) (fun _ ->
              pieces.(Random.State.int random 6))
          |> String.concat ""
        in
        check text
      done;
      (* Shift overlong, surrogate, out-of-range and truncated encodings
         through every checkpoint alignment, with U+10FFFF on the next line. *)
      for padding = 0 to 63 do
        check
          (String.make padding 'x'
         ^ "\xc0\x80\xed\xa0\x80\xf4\x90\x80\x80\xe2\x82\r\n"
         ^ "\xf4\x8f\xbf\xbf\r😀\xf0\x90\x80")
      done);
  it "should preserve positions across printable blocks and mixed endings"
    (fun () ->
      for width = 56 to 72 do
        let source =
          String.make width 'a' ^ "\xff😀\r\n"
          ^ String.make (128 - width) 'b'
          ^ "\rc\t\n"
        in
        let index = create source in
        let second = width + 7 in
        let third = 136 in
        equal_int ~expected:4 (Index.lines index);
        for byte = 0 to String.length source do
          let expected =
            if byte <= width then (0, byte)
            else if byte < width + 5 then (0, width + 1)
            else if byte < second then (0, width + 3)
            else if byte < third then (1, byte - second)
            else if byte < third + 3 then (2, byte - third)
            else (3, 0)
          in
          Test.assert_eq ~expected (at index byte)
        done;
        equal_int ~expected:second
          (Index.byte_offset index ~line:1 ~character:0);
        equal_int ~expected:third (Index.byte_offset index ~line:2 ~character:0);
        exhausted (fun () ->
            ignore (Index.create ~max_lines:3 (Source.of_string source)))
      done);
  it "should ensure that invalid positions and limits fail safely" (fun () ->
      let index = create "" in
      List.iter
        (fun offset ->
          invalid_argument (fun () ->
              let _ = Index.position index ~offset in
              ()))
        [ -1; 1; max_int ];
      List.iter
        (fun (line, character) ->
          invalid_argument (fun () ->
              ignore (Index.byte_offset index ~line ~character)))
        [ (-1, 0); (1, 0); (0, -1); (0, max_int) ];
      rejected "Index.byte_offset: invalid position" (fun () ->
          ignore (Index.byte_offset index ~line:0 ~character:(-1)));
      raises ~expected:"line budget exhaustion"
        ~matches:(function Index.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (Index.create ~max_lines:1 (Source.of_string "\n")));
      let malformed = create "\xff" in
      equal_int ~expected:1 (Index.byte_offset malformed ~line:0 ~character:1));
  (* A lone carriage return ends a line by itself, even as the last byte. *)
  it "should ensure that lone carriage returns end lines" (fun () ->
      let index = create "a\rb\r" in
      equal_int ~expected:3 (Index.lines index);
      require (at index 2 = (1, 0)) "the byte after a lone CR starts a line";
      require (at index 4 = (2, 0)) "a CR at the end starts an empty line";
      equal_int ~expected:4 (Index.byte_offset index ~line:2 ~character:0);
      let crlf = create "a\r\n" in
      equal_int ~expected:2 (Index.lines crlf);
      require (at crlf 3 = (1, 0)) "CRLF is one line ending");
  it "should split every short LF, CR, and other source like the model"
    (fun () ->
      (* Conformance with `split` and `count` in index.agda: the line starts
         the model assigns are the starts the index reports. *)
      let rec starts offset = function
        | [] -> []
        | '\r' :: '\n' :: rest -> (offset + 2) :: starts (offset + 2) rest
        | ('\r' | '\n') :: rest -> (offset + 1) :: starts (offset + 1) rest
        | _ :: rest -> starts (offset + 1) rest
      in
      let rec sources length =
        if length = 0 then [ "" ]
        else
          List.concat_map
            (fun tail -> List.map (fun head -> head ^ tail) [ "\n"; "\r"; "a" ])
            (sources (length - 1))
      in
      List.iter
        (fun source ->
          let index = create source in
          let expected = 0 :: starts 0 (List.of_seq (String.to_seq source)) in
          equal_int ~expected:(List.length expected) (Index.lines index);
          List.iteri
            (fun line start ->
              equal_int ~expected:start
                (Index.byte_offset index ~line ~character:0);
              let next byte =
                Option.value ~default:(String.length source)
                  (String.index_from_opt source start byte)
              in
              equal_int
                ~expected:(min (next '\r') (next '\n'))
                (Index.byte_offset_clamped index ~line ~character:max_int);
              require (at index start = (line, 0)) "line start position")
            expected)
        (List.concat_map sources (List.init 7 Fun.id)));
  it "should find the last line starting at or before every offset" (fun () ->
      (* Conformance with `position-line` in index.agda: the binary search
         returns the line whose start is the last one at or before the
         offset, so the next line starts after it. *)
      let rec sources length =
        if length = 0 then [ "" ]
        else
          List.concat_map
            (fun tail ->
              List.map (fun head -> head ^ tail) [ "\n"; "\r"; "a"; "\r\n" ])
            (sources (length - 1))
      in
      List.iter
        (fun source ->
          let index = create source in
          let starts =
            List.init (Index.lines index) (fun line ->
                Index.byte_offset index ~line ~character:0)
          in
          for offset = 0 to String.length source do
            let expected =
              List.fold_left
                (fun (line, found) start ->
                  (line + 1, if start <= offset then line else found))
                (0, 0) starts
              |> snd
            in
            equal_int ~expected (fst (at index offset))
          done)
        (List.concat_map sources (List.init 6 Fun.id)));
  (* U+FFFF is one UTF-16 unit; U+10000 is the first that takes two. *)
  it "should ensure that the surrogate boundary is U+10000" (fun () ->
      List.iter
        (fun (text, units) ->
          let index = create (text ^ "z") in
          let width = String.length text in
          require (at index width = (0, units)) "the column after the scalar";
          equal_int ~expected:width
            (Index.byte_offset index ~line:0 ~character:units))
        [ ("\xef\xbf\xbf", 1); ("\xf0\x90\x80\x80", 2) ];
      let index = create "\xf0\x90\x80\x80z" in
      rejected "Index.byte_offset: split UTF-16 scalar" (fun () ->
          ignore (Index.byte_offset index ~line:0 ~character:1));
      rejected "Index.byte_offset: column outside line" (fun () ->
          ignore (Index.byte_offset index ~line:0 ~character:4));
      let pair = create "\xf0\x90\x80\x80\xf0\x90\x80\x80" in
      rejected "Index.byte_offset: split UTF-16 scalar" (fun () ->
          ignore (Index.byte_offset pair ~line:0 ~character:3));
      (* Checkpoints past the first block count the same units. *)
      List.iter
        (fun (scalar, count, units) ->
          let text = String.concat "" (List.init count (fun _ -> scalar)) in
          let index = create (text ^ "z") in
          require
            (at index (String.length text) = (0, units))
            "the column after a checkpoint")
        [ ("\xef\xbf\xbf", 30, 30); ("\xf0\x90\x80\x80", 20, 40) ]);
  it "should ensure that limits are inclusive" (fun () ->
      let source = Source.of_string "a\r\n😀\xe2\x82" in
      let size = Source.length source in
      let index = Index.create ~max_bytes:size ~max_lines:2 source in
      Test.assert_eq ~expected:(1, 4) (at index size);
      ignore (Index.create ~max_bytes:0 (Source.of_string ""));
      exhausted (fun () -> ignore (Index.create ~max_bytes:(size - 1) source));
      exhausted (fun () -> ignore (Index.create ~max_lines:1 source));
      exhausted (fun () ->
          ignore (Index.create ~max_lines:0 (Source.of_string "")));
      List.iter
        (fun (max_bytes, max_lines) ->
          rejected "Index.create: negative limit" (fun () ->
              ignore (Index.create ~max_bytes ~max_lines source)))
        [ (-1, 1); (1, -1) ];
      rejected "Index.byte_offset: invalid position" (fun () ->
          ignore (Index.byte_offset (create "a\nb") ~line:2 ~character:0)));
  it "should agree with indexed offsets for a completed prefix scan" (fun () ->
      let text = "a😀\r\nβz\n" in
      let source = Source.of_string text in
      let index = create text in
      List.iter
        (fun (line, character) ->
          let expected = Index.byte_offset_clamped index ~line ~character in
          require
            (Index.byte_offset_prefix source ~max_bytes:11 ~line ~character
            = Some expected)
            "the prefix and indexed offsets differ")
        [ (0, 1); (0, 3); (0, 99); (1, 1); (1, 99); (2, 0); (2, 1) ];
      require
        (Index.byte_offset_prefix source ~max_bytes:3 ~line:0 ~character:3
        = None)
        "the prefix split a UTF-8 scalar";
      require
        (Index.byte_offset_prefix source ~max_bytes:6 ~line:1 ~character:0
        = None)
        "the prefix split a CRLF";
      rejected "Index.byte_offset_prefix: split UTF-16 scalar" (fun () ->
          ignore
            (Index.byte_offset_prefix source ~max_bytes:11 ~line:0 ~character:2)));
  it "should defer scalar and CRLF decisions at the prefix boundary" (fun () ->
      let prefix ~max_bytes ~line ~character text =
        Index.byte_offset_prefix (Source.of_string text) ~max_bytes ~line
          ~character
      in
      List.iter
        (fun (text, max_bytes) ->
          Test.assert_eq ~expected:None
            (prefix text ~max_bytes ~line:0 ~character:1))
        [
          ("\xc2x", 1);
          ("\xc2\xa2", 1);
          ("\xe0\xa0x", 2);
          ("\xe0\xa0\x80", 2);
          ("\xf0\x90\x80x", 3);
          ("\xf0\x90\x80\x80", 3);
        ];
      Test.assert_eq ~expected:(Some 1)
        (prefix "\xe0x!" ~max_bytes:2 ~line:0 ~character:1);
      Test.assert_eq ~expected:(Some 1)
        (prefix "\xc2" ~max_bytes:1 ~line:0 ~character:1);
      (* The known source length rules out a four-byte scalar even when
         only the lead is visible. With room for a fourth byte, defer. *)
      Test.assert_eq ~expected:(Some 1)
        (prefix "\xf0\x90\x80" ~max_bytes:1 ~line:0 ~character:1);
      Test.assert_eq ~expected:None
        (prefix "\xf0\x90\x80\x80" ~max_bytes:1 ~line:0 ~character:1);
      List.iter
        (fun (text, start) ->
          Test.assert_eq ~expected:None
            (prefix text ~max_bytes:1 ~line:1 ~character:0);
          Test.assert_eq ~expected:(Some start)
            (prefix text ~max_bytes:2 ~line:1 ~character:0);
          Test.assert_eq ~expected:(Some 0)
            (prefix text ~max_bytes:1 ~line:0 ~character:99))
        [ ("\rX", 1); ("\r\n", 2) ];
      Test.assert_eq ~expected:(Some 1)
        (prefix "\r" ~max_bytes:1 ~line:1 ~character:0));
  it "should reject invalid prefix queries and stop at the byte budget"
    (fun () ->
      let source = Source.of_string "ab\ncd\n" in
      let prefix ~max_bytes ~line ~character =
        Index.byte_offset_prefix source ~max_bytes ~line ~character
      in
      List.iter
        (fun (max_bytes, line, character) ->
          rejected "Index.byte_offset_prefix: invalid position or budget"
            (fun () -> ignore (prefix ~max_bytes ~line ~character)))
        [ (-1, 0, 0); (8, -1, 0); (8, 0, -1) ];
      rejected "Index.byte_offset_prefix: line outside source" (fun () ->
          ignore (prefix ~max_bytes:8 ~line:3 ~character:0));
      require (prefix ~max_bytes:1 ~line:1 ~character:0 = None) "line budget";
      require (prefix ~max_bytes:2 ~line:0 ~character:3 = None) "column budget";
      require
        (prefix ~max_bytes:2 ~line:0 ~character:2 = Some 2)
        "an exact column budget";
      require
        (prefix ~max_bytes:0 ~line:0 ~character:0 = Some 0)
        "an empty budget at the origin");
  (* The defaults admit 16 MiB and one million lines, and nothing more. *)
  it "should handle the default limits" (fun () ->
      let size = 16 * 1024 * 1024 in
      let tail = "\xe2\x82\r\n😀\xf0\x90\x80" in
      let start = size - String.length tail in
      let bytes = Bytes.make size 'a' in
      Bytes.blit_string tail 0 bytes start (String.length tail);
      let index = create (Bytes.unsafe_to_string bytes) in
      Test.assert_eq ~expected:(0, start + 2) (at index (start + 3));
      Test.assert_eq ~expected:(1, 5) (at index size);
      equal_int ~expected:size (Index.byte_offset index ~line:1 ~character:5);
      exhausted (fun () -> ignore (create (String.make (size + 1) 'a')));
      let source = Source.of_string (String.make 999_999 '\n') in
      let before = Gc.allocated_bytes () in
      let index = Index.create source in
      let allocated = Gc.allocated_bytes () -. before in
      equal_int ~expected:1_000_000 (Index.lines index);
      equal_int ~expected:999_999
        (Index.byte_offset_clamped index ~line:999_999 ~character:max_int);
      (* One word per line plus checkpoints, the index and counter overhead. *)
      if allocated > 1_100_000. *. float_of_int (Sys.word_size / 8) then
        failf "one million lines allocated %.0f bytes" allocated;
      exhausted (fun () -> ignore (create (String.make 1_000_000 '\n'))));
  it "should ensure that position queries do not allocate per operation"
    (fun () ->
      let index = create (String.make 4096 'a' ^ "😀") in
      Gc.full_major ();
      let before = Gc.allocated_bytes () in
      let checksum = ref 0 in
      for _ = 1 to 100000 do
        let point = Index.position index ~offset:4100 in
        checksum :=
          !checksum
          + Index.byte_offset index ~line:point.#line
              ~character:point.#character
      done;
      let allocated = Gc.allocated_bytes () -. before in
      equal_int ~expected:410000000 !checksum;
      if allocated > 512. then
        failf "position queries allocated %.0f bytes" allocated)
