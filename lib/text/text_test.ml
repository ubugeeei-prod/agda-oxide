let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, same, raises = Test.(equal_string, same, raises)
let invalid_argument = Test.invalid_argument
let measure_allocation = Test.measure_allocation

let () =
  describe "text" @@ fun it ->
  let text = Text.of_string in
  it "should report the exact byte after a long valid prefix" (fun () ->
      let prefix = String.make 4095 'a' ^ "λ例😀" ^ String.make 32 'b' in
      same prefix (Text.to_string (text prefix));
      List.iter
        (fun tail ->
          raises ~expected:"first malformed byte"
            ~matches:(function
              | Text.Invalid_utf8 offset -> offset = String.length prefix
              | _ -> false)
            (fun () -> ignore (text (prefix ^ tail))))
        [ "\x80"; "\xed\xa0\x80\xff"; "\xf0\x90\x80" ]);

  let[@inline never] detach_small_value weak =
    let parent = String.make 1048576 'x' in
    Weak.set weak 0 (Some parent);
    Text.detach (Text.slice (text parent) ~byte_start:17 ~byte_length:1)
  in
  it "should handle immutable validation and mutable-input ownership" (fun () ->
      let bytes = "aéλ😀\000" in
      let value = text bytes in
      same bytes (Text.to_string value);
      equal_int ~expected:10 (Text.byte_length value);
      equal_int ~expected:5 (Text.scalar_length value);
      let mutable_bytes = Bytes.of_string bytes in
      let snapshot = Text.of_bytes mutable_bytes in
      Bytes.set mutable_bytes 0 '\255';
      equal_string ~expected:bytes (Text.to_string snapshot));
  it "should ensure that malformed sequences report their origin" (fun () ->
      List.iter
        (fun invalid ->
          let input = "ok" ^ invalid in
          raises ~expected:"the first malformed byte"
            ~matches:(function Text.Invalid_utf8 2 -> true | _ -> false)
            (fun () -> ignore (text input)))
        [
          "\128";
          "\192\128";
          "\224\128\128";
          "\237\160\128";
          "\244\144\128\128";
          "\245\128\128\128";
          "\194";
          "\226\130";
          "\240\159\152";
          "\255";
        ]);
  it "should ensure that borrowed ranges preserve scalar boundaries" (fun () ->
      let value = text "aéλ😀z" in
      let boundaries = [ 0; 1; 3; 5; 9; 10 ] in
      for start = 0 to 10 do
        for length = 0 to 10 - start do
          if List.mem start boundaries && List.mem (start + length) boundaries
          then (
            let view = Text.slice value ~byte_start:start ~byte_length:length in
            same (Text.to_string value) (Text.to_string view.#text);
            equal_string
              ~expected:(String.sub (Text.to_string value) start length)
              (Text.to_string (Text.detach view)))
          else
            invalid_argument (fun () ->
                let _ =
                  Text.slice value ~byte_start:start ~byte_length:length
                in
                ())
        done
      done;
      List.iter
        (fun (start, length) ->
          invalid_argument (fun () ->
              let _ = Text.slice value ~byte_start:start ~byte_length:length in
              ()))
        [ (-1, 0); (0, -1); (11, 0); (max_int, 0); (0, max_int) ];
      let view = Text.slice value ~byte_start:1 ~byte_length:8 in
      let nested = Text.subslice view ~byte_start:2 ~byte_length:6 in
      equal_string ~expected:"λ😀" (Text.to_string (Text.detach nested));
      invalid_argument (fun () ->
          let _ = Text.subslice view ~byte_start:0 ~byte_length:9 in
          ());
      invalid_argument (fun () ->
          let _ = Text.subslice view ~byte_start:1 ~byte_length:0 in
          ()));
  it "should ensure that views never reach the bytes around them" (fun () ->
      let value = text "abcdef" in
      let view = Text.slice value ~byte_start:1 ~byte_length:2 in
      List.iter
        (fun (start, length, expected) ->
          equal_string ~expected
            (Text.to_string
               (Text.detach
                  (Text.subslice view ~byte_start:start ~byte_length:length))))
        [ (0, 0, ""); (0, 2, "bc"); (1, 1, "c"); (2, 0, "") ];
      List.iter
        (fun (start, length) ->
          invalid_argument (fun () ->
              let _ =
                Text.subslice view ~byte_start:start ~byte_length:length
              in
              ()))
        [ (-1, 1); (0, 3); (2, 1); (3, 0) ];
      invalid_argument (fun () ->
          let _ = Text.next view ~byte_offset:2 in
          ());
      (* The range check rejects a range past the text, before reading it. *)
      raises ~expected:"Text.slice: range must end on scalar boundaries"
        ~matches:(function
          | Invalid_argument message ->
              String.equal message
                "Text.slice: range must end on scalar boundaries"
          | _ -> false)
        (fun () ->
          let _ = Text.slice value ~byte_start:1 ~byte_length:6 in
          ()));
  it "should ensure that scalar cursors and folds preserve order" (fun () ->
      let value = text "aéλ😀" in
      let view = Text.slice value ~byte_start:1 ~byte_length:8 in
      let first = Text.next view ~byte_offset:0 in
      equal_int ~expected:0xe9 (Uchar.to_int first.#scalar);
      equal_int ~expected:2 first.#next_byte_offset;
      let second = Text.next view ~byte_offset:first.#next_byte_offset in
      equal_int ~expected:0x3bb (Uchar.to_int second.#scalar);
      let third = Text.next view ~byte_offset:second.#next_byte_offset in
      equal_int ~expected:0x1f600 (Uchar.to_int third.#scalar);
      equal_int ~expected:8 third.#next_byte_offset;
      List.iter
        (fun offset ->
          invalid_argument (fun () ->
              let _ = Text.next view ~byte_offset:offset in
              ()))
        [ -1; 1; 3; 5; 6; 7; 8; max_int ];
      let sum =
        Text.fold_slice (fun sum scalar -> sum + Uchar.to_int scalar) 0 view
      in
      equal_int ~expected:(0xe9 + 0x3bb + 0x1f600) sum;
      equal_int ~expected:4
        (Text.fold_scalars (fun count _ -> count + 1) 0 value);
      equal_int ~expected:0
        (Text.fold_scalars (fun count _ -> count + 1) 0 Text.empty));
  it "should ensure that exactly the scalar starts are boundaries" (fun () ->
      (* text.agda proves boundary-exact, fold-slice, and scalar-length: an
         offset is accepted exactly when it lies between two scalars, and
         the cursor loop visits every scalar once, in order. *)
      let scalars = [ 0x61; 0xe9; 0x20ac; 0x1f600; 0x7f; 0x800; 0x10ffff ] in
      let buffer = Buffer.create 32 in
      let starts =
        List.map
          (fun scalar ->
            let start = Buffer.length buffer in
            Buffer.add_utf_8_uchar buffer (Uchar.of_int scalar);
            start)
          scalars
      in
      let value = text (Buffer.contents buffer) in
      let length = Text.byte_length value in
      for offset = 0 to length do
        let aligned = offset = length || List.mem offset starts in
        match Text.slice value ~byte_start:offset ~byte_length:0 with
        | _ -> require aligned "a cut inside a scalar was accepted"
        | exception Invalid_argument _ ->
            require (not aligned) "a scalar start was refused"
      done;
      Test.assert_eq ~expected:scalars
        (List.rev
           (Text.fold_scalars
              (fun visited scalar -> Uchar.to_int scalar :: visited)
              [] value));
      equal_int ~expected:(List.length scalars) (Text.scalar_length value));
  it "should ensure that equality preserves exact spelling" (fun () ->
      let composed = text "é" in
      let decomposed = text "é" in
      require
        (not (Text.equal composed decomposed))
        "equality silently normalized text";
      equal_int ~expected:1 (Text.scalar_length composed);
      equal_int ~expected:2 (Text.scalar_length decomposed);
      require (Text.equal composed (text "é")) "equal scalar sequences differ");
  it "should ensure that builders publish immutable values" (fun () ->
      let buffer = Text.build ~initial_capacity:0 ~limit:8 in
      Text.append buffer (text "λ");
      let published = Text.contents buffer in
      Text.append_scalar buffer (Uchar.of_int 0x1f600);
      let suffix = Text.slice (text "!z") ~byte_start:0 ~byte_length:1 in
      Text.append_slice buffer suffix;
      equal_string ~expected:"λ😀!" (Text.to_string (Text.contents buffer));
      invalid_argument (fun () -> Text.append_scalar buffer (Uchar.of_int 0xe9));
      equal_string ~expected:"λ😀!" (Text.to_string (Text.contents buffer));
      Text.clear buffer;
      Text.append buffer (text "new");
      equal_string ~expected:"λ" (Text.to_string published));
  it "should ensure that all Unicode scalars round-trip" (fun () ->
      let buffer = Text.build ~initial_capacity:4 ~limit:4 in
      for code = 0 to 0x10ffff do
        if code < 0xd800 || code > 0xdfff then (
          let scalar = Uchar.of_int code in
          Text.clear buffer;
          Text.append_scalar buffer scalar;
          let value = Text.contents buffer in
          equal_int
            ~expected:(Uchar.utf_8_byte_length scalar)
            (Text.byte_length value);
          let view =
            Text.slice value ~byte_start:0 ~byte_length:(Text.byte_length value)
          in
          equal_int ~expected:code
            (Uchar.to_int (Text.next view ~byte_offset:0).#scalar))
      done);
  it "should ensure that detaching releases large parents" (fun () ->
      let weak = Weak.create 1 in
      let detached = detach_small_value weak in
      Gc.full_major ();
      require
        (not (Weak.check weak 0))
        "detached text retained its large parent";
      equal_string ~expected:"x" (Text.to_string detached));
  it "should ensure that validation and views allocate no per-call storage"
    (fun () ->
      let bytes = "aéλ😀" in
      let iterations = 100000 in
      measure_allocation "validated_utf8_view_cursor" ~iterations
        ~expected:(iterations * 0x3bb) (fun () ->
          let sum = ref 0 in
          for _ = 1 to iterations do
            let value = text bytes in
            let view = Text.slice value ~byte_start:1 ~byte_length:8 in
            let step = Text.next view ~byte_offset:2 in
            sum := !sum + Uchar.to_int step.#scalar
          done;
          !sum))
