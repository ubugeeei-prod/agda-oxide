type slot = { value : Inline.t; ordinal : int }

let () =
  Test.describe "agx-text-inline" @@ fun it ->
  it "should decode every byte in every inline position" (fun () ->
      for length = 0 to Inline.max_inline_bytes do
        for index = 0 to length - 1 do
          for byte = 0 to 255 do
            let key =
              String.init length (fun offset ->
                  if index = offset then Char.chr byte else '\255')
            in
            let source = "!" ^ key ^ "." in
            let value = Inline.of_short_slice source ~start:1 ~length in
            Test.equal_int ~expected:length (Inline.length value);
            Test.equal_int ~expected:byte (Char.code (Inline.get value index));
            Test.equal_string ~expected:key (Inline.to_string value)
          done
        done
      done);
  it "should preserve empty strings and distinguish zero-padded lengths"
    (fun () ->
      let empty = Inline.of_short_slice "!" ~start:1 ~length:0 in
      Test.equal_int ~expected:0 (Inline.length empty);
      Test.equal_string ~expected:"" (Inline.to_string empty);
      Test.require
        (Inline.equal empty (Inline.of_string ""))
        "empty bytes differ";
      Test.require
        (not (Inline.equal empty (Inline.of_string "\000")))
        "zero is empty";
      Test.require
        (not (Inline.equal (Inline.of_string "a") (Inline.of_string "a\000")))
        "zero padding changed identity");
  it "should compare packed words exactly when the bytes are equal" (fun () ->
      (* Conformance with `word-injective` in inline.agda: inline words over
         boundary bytes, including zero padding, agree with String.equal. *)
      let rec strings length =
        if length = 0 then [ "" ]
        else
          List.concat_map
            (fun tail ->
              List.map (fun byte -> byte ^ tail) [ "\000"; "\001"; "\255" ])
            (strings (length - 1))
      in
      let inputs =
        List.concat_map strings (List.init 5 Fun.id)
        @ [
            String.make Inline.max_inline_bytes '\000';
            String.make Inline.max_inline_bytes '\255';
          ]
      in
      List.iter
        (fun left ->
          List.iter
            (fun right ->
              Test.assert_eq ~expected:(String.equal left right)
                (Inline.equal (Inline.of_string left) (Inline.of_string right)))
            inputs)
        inputs);
  it "should share immutable spilled strings on construction and conversion"
    (fun () ->
      let source =
        Bytes.make (Inline.max_inline_bytes + 1) '\255' |> Bytes.to_string
      in
      let value = Inline.of_string source in
      Test.same source (Inline.to_string value);
      let boxed = { value; ordinal = 3 } in
      Test.equal_int ~expected:3 boxed.ordinal;
      Test.same source (Inline.to_string boxed.value);
      let separate = Bytes.of_string source |> Bytes.to_string in
      Test.require (source != separate) "expected two backing strings";
      Test.require
        (Inline.equal value (Inline.of_string separate))
        "equal bytes differ";
      Test.require
        (not (Inline.equal value (Inline.of_string "short")))
        "spill and inline are equal");
  it "should own only the requested byte range when copying a spill" (fun () ->
      let body = "λ\000\255\128payload" in
      let source = "left" ^ body ^ "right" in
      let value =
        Inline.copy_slice source ~start:4 ~length:(String.length body)
      in
      let result = Inline.to_string value in
      Test.equal_string ~expected:body result;
      Test.same result (Inline.to_string value);
      for index = 0 to String.length body - 1 do
        Test.equal_int
          ~expected:(Char.code body.[index])
          (Char.code (Inline.get value index))
      done);
  it "should copy inline and spilled bytes into existing storage" (fun () ->
      List.iter
        (fun input ->
          let value = Inline.of_string input in
          let target = Bytes.make (String.length input + 2) '!' in
          Inline.blit value ~into:target ~at:1;
          Test.equal_string
            ~expected:("!" ^ input ^ "!")
            (Bytes.to_string target))
        [ ""; "\255\000"; "long\255\000malformed" ]);
  it "should reject invalid lengths and signed or overflowing offsets"
    (fun () ->
      List.iter
        (fun (start, length) ->
          Test.invalid_argument (fun () ->
              let _ = Inline.copy_slice "one" ~start ~length in
              ());
          Test.invalid_argument (fun () ->
              let _ = Inline.of_short_slice "one" ~start ~length in
              ()))
        [ (-1, 0); (0, -1); (4, 0); (2, 2); (max_int, 1); (0, max_int) ];
      let long = String.make (Inline.max_inline_bytes + 1) 'x' in
      Test.invalid_argument (fun () ->
          let _ =
            Inline.of_short_slice long ~start:0 ~length:(String.length long)
          in
          ());
      let value = Inline.of_string "abc" in
      Test.invalid_argument (fun () -> ignore (Inline.get value (-1)));
      Test.invalid_argument (fun () -> ignore (Inline.get value 3));
      Test.invalid_argument (fun () ->
          Inline.blit value ~into:(Bytes.create 3) ~at:1);
      Test.invalid_argument (fun () ->
          Inline.blit value ~into:(Bytes.create 8) ~at:max_int));
  it "should pack, read, and share bytes without per-operation allocation"
    (fun () ->
      let source = Sys.opaque_identity "zzab\000\255123-" in
      let long = Sys.opaque_identity "file:///definitions/Monad.agda" in
      let target = Bytes.create 32 in
      Test.measure_allocation "inline borrowed slice and shared spill"
        ~iterations:10_000 ~expected:30_000 (fun () ->
          let mutable checksum = 0 in
          for _ = 1 to 10_000 do
            let packed = Inline.of_short_slice source ~start:2 ~length:3 in
            let spill = Inline.of_string long in
            Inline.blit spill ~into:target ~at:0;
            if Inline.get packed 2 = '\000' && Inline.to_string spill == long
            then checksum <- checksum + Inline.length packed
          done;
          checksum))
