let describe, require, fail, equal_int =
  Test.(describe, require, fail, equal_int)

let equal_string, invalid_argument = Test.(equal_string, invalid_argument)

let agrees_with_standard text =
  if Utf8.valid text <> String.is_valid_utf_8 text then
    fail (Printf.sprintf "validator differs on %S" text)

let () =
  describe "utf8" @@ fun it ->
  it "should return the first malformed offset across ASCII word boundaries"
    (fun () ->
      let check input =
        let length = String.length input in
        let rec first offset =
          if offset = length then offset
          else
            let decoded = String.get_utf_8_uchar input offset in
            if Uchar.utf_decode_is_valid decoded then
              first (offset + Uchar.utf_decode_length decoded)
            else offset
        in
        equal_int ~expected:(first 0) (Utf8.valid_prefix_length input)
      in
      check "";
      for lane = 0 to 64 do
        let prefix = String.make lane 'x' ^ "λ例😀" ^ String.make 32 'y' in
        check prefix;
        for byte = 0 to 255 do
          let text = prefix ^ String.make 1 (Char.chr byte) in
          check text;
          check (text ^ "\x80\x80\x80" ^ "λ" ^ "\xff")
        done
      done);
  it "should classify every byte in every ASCII word lane" (fun () ->
      for lane = 0 to 31 do
        for byte = 0 to 255 do
          let text = Bytes.make 32 'a' in
          Bytes.set text lane (Char.chr byte);
          let text = Bytes.unsafe_to_string text in
          agrees_with_standard text;
          agrees_with_standard ("λ例" ^ text)
        done
      done);
  it "should preserve scalar validation across word and input boundaries"
    (fun () ->
      let scalars =
        [
          "";
          "\x7f";
          "\xc2\x80";
          "\xdf\xbf";
          "\xe0\xa0\x80";
          "\xed\x9f\xbf";
          "\xee\x80\x80";
          "\xf0\x90\x80\x80";
          "\xf4\x8f\xbf\xbf";
          "\x80";
          "\xc0\x80";
          "\xe0\x9f\xbf";
          "\xed\xa0\x80";
          "\xf0\x8f\xbf\xbf";
          "\xf4\x90\x80\x80";
          "\xf5\x80\x80\x80";
          "\xc2";
          "\xe2\x82";
          "\xf0\x90\x80";
        ]
      in
      for prefix = 0 to 64 do
        List.iter
          (fun scalar ->
            let text = String.make prefix '\x00' ^ scalar in
            agrees_with_standard text;
            agrees_with_standard (text ^ String.make 9 '\x7f'))
          scalars
      done);
  it "should validate every byte after repeated ASCII and Unicode runs"
    (fun () ->
      for lane = 0 to 7 do
        for gap = 0 to 16 do
          let prefix =
            String.make lane 'a' ^ "λ例😀" ^ String.make gap '\x7f' ^ "∀"
            ^ String.make (40 - gap) '\000'
          in
          for byte = 0 to 255 do
            let text = prefix ^ String.make 1 (Char.chr byte) in
            agrees_with_standard text;
            agrees_with_standard
              (text ^ "\x80\x80\x80" ^ "λ" ^ String.make 17 'z')
          done;
          List.iter
            (fun tail -> agrees_with_standard (prefix ^ tail))
            [ "😀λ"; "\xc2\x80"; "\xed\xa0\x80"; "\xf0\x90\x80"; "→x→" ]
        done
      done);
  it "should distinguish an incomplete prefix from a malformed prefix"
    (fun () ->
      let check text offset limit expected =
        let decoded = Utf8.decode_prefix text ~offset ~limit in
        Test.assert_eq ~expected (decoded.#scalar, decoded.#width)
      in
      List.iter
        (fun (text, offset, limit) -> check text offset limit (-1, 0))
        [
          ("\xc2x", 0, 1);
          ("a\xc2\xa2", 1, 2);
          ("\xe0\xa0x", 0, 2);
          ("\xf0\x90\x80x", 0, 3);
        ];
      List.iter
        (fun (text, limit) -> check text 0 limit (-1, 1))
        [
          ("\xc2", 1);
          ("\xe0\x9f\x80", 2);
          ("\xed\xa0x", 2);
          ("\xf0\x8f\x80\x80", 2);
          ("\xf4\x90\x80x", 2);
          ("\xf0\x90x!", 3);
        ];
      check "a\xf0\x90\x80\x80x" 1 5 (0x10000, 4);
      List.iter
        (fun (offset, limit) ->
          invalid_argument (fun () ->
              let _ = Utf8.decode_prefix "xyz" ~offset ~limit in
              ()))
        [ (-1, 1); (1, 1); (0, 4) ]);
  it "should scan long alternating inputs without growing the stack" (fun () ->
      let text = String.init 900_000 (fun i -> "xλ".[i mod 3]) in
      require (Utf8.valid text) "rejected a long valid input";
      require (not (Utf8.valid (text ^ "\x80"))) "missed a stray continuation");
  it "should ensure that every Unicode scalar agrees with the standard encoder"
    (fun () ->
      let buffer = Bytes.create 4 in
      let encoded = Bytes.create 4 in
      for scalar = 0 to 0x10ffff do
        if Uchar.is_valid scalar then (
          let width = Bytes.set_utf_8_uchar buffer 0 (Uchar.of_int scalar) in
          equal_int ~expected:width (Utf8.encode_into encoded ~offset:0 scalar);
          for index = 0 to width - 1 do
            require
              (Bytes.get encoded index = Bytes.get buffer index)
              "owned encoder differs from the standard encoder"
          done;
          let text = Bytes.sub_string buffer 0 width in
          require (Utf8.valid text) "rejected a canonical scalar";
          let decoded = Utf8.decode text ~offset:0 in
          equal_int ~expected:scalar decoded.#scalar;
          equal_int ~expected:width decoded.#width)
        else
          invalid_argument (fun () ->
              ignore (Utf8.encode_into encoded ~offset:0 scalar))
      done);
  it "should accept only the canonical encoding of each scalar" (fun () ->
      (* Conformance with `decode-injective` and `no-surrogate` in
         utf8.agda: every accepted sequence re-encodes to its own bytes, so
         no scalar has a second, overlong, or surrogate encoding. *)
      let text = Bytes.create 4 in
      let encoded = Bytes.create 4 in
      for first = 0 to 255 do
        for second = 0 to 255 do
          List.iter
            (fun (third, fourth) ->
              Bytes.set text 0 (Char.chr first);
              Bytes.set text 1 (Char.chr second);
              Bytes.set text 2 (Char.chr third);
              Bytes.set text 3 (Char.chr fourth);
              let decoded = Utf8.decode (Bytes.to_string text) ~offset:0 in
              if decoded.#scalar >= 0 then (
                require
                  (decoded.#scalar < 0xd800 || decoded.#scalar > 0xdfff)
                  "decoded a surrogate";
                let width =
                  Utf8.encode_into encoded ~offset:0 decoded.#scalar
                in
                equal_int ~expected:decoded.#width width;
                require
                  (Bytes.sub encoded 0 width = Bytes.sub text 0 width)
                  "accepted a noncanonical sequence"))
            [ (0x80, 0x80); (0x80, 0xbf); (0xbf, 0x80); (0xbf, 0xbf) ]
        done
      done);
  (* Bytes around the written scalar keep their values. *)
  it "should ensure that encoding writes only its own bytes" (fun () ->
      List.iter
        (fun scalar ->
          let output = Bytes.make 8 '\x55' in
          let width = Utf8.encode_into output ~offset:2 scalar in
          for index = 0 to 7 do
            if index < 2 || index >= 2 + width then
              require
                (Bytes.get output index = '\x55')
                (Printf.sprintf "encoding U+%04X changed byte %d" scalar index)
          done)
        [ 0x41; 0xe9; 0x20ac; 0x1f600 ]);
  it "should ensure that malformed sequences are rejected one byte at a time"
    (fun () ->
      List.iter
        (fun text ->
          require (not (Utf8.valid text)) "malformed UTF-8 was accepted";
          let decoded = Utf8.decode text ~offset:0 in
          equal_int ~expected:(-1) decoded.#scalar;
          equal_int ~expected:1 decoded.#width)
        [
          "\x80";
          "\xc0\x80";
          "\xc1\xbf";
          "\xc2";
          "\xe0\x80\x80";
          "\xed\xa0\x80";
          "\xf0\x80\x80\x80";
          "\xf4\x90\x80\x80";
          "\xf5\x80\x80\x80";
          "\xff";
          "\xe2\x82";
          "\xf0\x90\x80";
          (* A lead byte followed by a byte that does not continue it. *)
          "\xc2A";
          "\xe2\x82A";
          "\xf0\x90\x80A";
        ]);
  it "should ensure that 20,000 byte sequences agree with the standard decoder"
    (fun () ->
      let random = Random.State.make [| 0x3629 |] in
      for _ = 1 to 20000 do
        let text =
          String.init
            (1 + Random.State.int random 8)
            (fun _ -> Char.chr (Random.State.int random 256))
        in
        for offset = 0 to String.length text - 1 do
          let expected = String.get_utf_8_uchar text offset in
          let actual = Utf8.decode text ~offset in
          if Uchar.utf_decode_is_valid expected then (
            equal_int
              ~expected:(Uchar.to_int (Uchar.utf_decode_uchar expected))
              actual.#scalar;
            equal_int ~expected:(Uchar.utf_decode_length expected) actual.#width)
          else (
            equal_int ~expected:(-1) actual.#scalar;
            equal_int ~expected:1 actual.#width)
        done
      done);
  it "should ensure that whitespace and boundaries are explicit" (fun () ->
      require (Utf8.valid "") "empty input is invalid";
      require (Utf8.valid "Agda λ → ∀\000") "valid input was rejected";
      List.iter
        (fun scalar -> require (Utf8.is_space scalar) "a space was missed")
        [ 9; 10; 13; 32; 0xa0; 0x2003; 0x2028; 0x3000 ];
      List.iter
        (fun scalar ->
          require (not (Utf8.is_space scalar)) "a non-space matched")
        [ -1; 0; 0x41; 0x200b; 0x10ffff ];
      List.iter
        (fun offset ->
          invalid_argument (fun () ->
              let _ = Utf8.decode "a" ~offset in
              ()))
        [ -1; 1; min_int; max_int ]);
  it "should ensure that rejected encoding preserves the destination" (fun () ->
      let output = Bytes.of_string "sentinel" in
      List.iter
        (fun scalar ->
          invalid_argument (fun () ->
              ignore (Utf8.encode_into output ~offset:0 scalar));
          equal_string ~expected:"sentinel" (Bytes.to_string output))
        [ -1; 0xd800; 0xdfff; 0x110000; max_int ];
      List.iter
        (fun offset ->
          invalid_argument (fun () ->
              ignore (Utf8.encode_into output ~offset 0x10ffff));
          equal_string ~expected:"sentinel" (Bytes.to_string output))
        [ -1; 7; max_int ]);
  it "should cut a prefix only at a scalar boundary" (fun () ->
      let texts =
        [
          "";
          "abc";
          "a\xc3\xa9";
          "\xe7\x8c\xab\xe7\x8c\xab";
          "\xf0\x9f\x98\x80!";
          "\x80\x80";
        ]
      in
      List.iter
        (fun text ->
          for limit = -1 to String.length text + 1 do
            let cut = Utf8.prefix_length text ~limit in
            let expected =
              if limit >= String.length text then String.length text
              else
                let cut = ref (max 0 limit) in
                while !cut > 0 && Char.code text.[!cut] land 0xc0 = 0x80 do
                  decr cut
                done;
                !cut
            in
            equal_int ~expected cut;
            if String.is_valid_utf_8 text then
              require
                (String.is_valid_utf_8 (String.sub text 0 cut))
                "a valid text was cut inside a scalar"
          done)
        texts)
