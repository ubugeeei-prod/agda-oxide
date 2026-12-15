let describe, require, equal_string = Test.(describe, require, equal_string)
let same, fail, failf, assert_eq = Test.(same, fail, failf, assert_eq)

let () =
  describe "source" @@ fun it ->
  let source_examples = [ ""; "a"; "abc"; "\000\255"; "α → β"; "a\r\nb\n" ] in

  let inserted_examples = [ ""; "x"; "\000"; "λ"; "\255\128" ] in

  let reference_slice bytes ~start ~length =
    try Some (String.sub bytes start length) with Invalid_argument _ -> None
  in

  let for_each_range bytes exercise =
    let size = String.length bytes in
    for start = -1 to size + 1 do
      for length = -1 to size + 1 do
        exercise ~start ~length
      done
    done
  in
  it "should ensure that slices agree with the byte sequence" (fun () ->
      List.iter
        (fun bytes ->
          let snapshot = Source.of_string bytes in
          for_each_range bytes (fun ~start ~length ->
              match
                ( reference_slice bytes ~start ~length,
                  Source.slice snapshot ~start ~length )
              with
              | None, None -> ()
              | Some expected, Some actual -> equal_string ~expected actual
              | _ ->
                  failf "slice range disagrees: source=%S start=%d length=%d"
                    bytes start length))
        source_examples);
  it "should copy whole snapshots, including empty ones" (fun () ->
      List.iter
        (fun length ->
          let snapshot = Source.of_string (String.init length Char.chr) in
          match Source.slice snapshot ~start:0 ~length with
          | None -> fail "a whole-snapshot slice was rejected"
          | Some copy ->
              equal_string ~expected:(Source.bytes snapshot) copy;
              require
                (copy != Source.bytes snapshot)
                "the slice reused its source")
        [ 0; 1; 256 ]);
  it
    "should ensure that replacement preserves surrounding bytes and old \
     snapshots" (fun () ->
      let reference_replacement bytes ~start ~removed ~inserted =
        String.sub bytes 0 start ^ inserted
        ^ String.sub bytes (start + removed)
            (String.length bytes - start - removed)
      in
      List.iter
        (fun bytes ->
          let snapshot = Source.of_string bytes in
          for_each_range bytes (fun ~start ~length:removed ->
              let valid =
                Option.is_some (reference_slice bytes ~start ~length:removed)
              in
              List.iter
                (fun inserted ->
                  match
                    (valid, Source.replace snapshot ~start ~removed ~inserted)
                  with
                  | false, Error Source.Invalid_range -> ()
                  | true, Ok edited ->
                      equal_string
                        ~expected:
                          (reference_replacement bytes ~start ~removed ~inserted)
                        (Source.bytes edited);
                      equal_string ~expected:bytes (Source.bytes snapshot)
                  | _ ->
                      failf
                        "replacement range disagrees: source=%S start=%d \
                         removed=%d inserted=%S"
                        bytes start removed inserted)
                inserted_examples))
        source_examples);
  it "should ensure that no-op edits preserve identity" (fun () ->
      List.iter
        (fun bytes ->
          let snapshot = Source.of_string bytes in
          match
            Source.replace snapshot ~start:(String.length bytes) ~removed:0
              ~inserted:""
          with
          | Ok unchanged -> same snapshot unchanged
          | Error _ -> fail "a valid no-op edit was rejected")
        source_examples);
  it "should ensure that slice equality agrees with independent copies"
    (fun () ->
      List.iter
        (fun left ->
          List.iter
            (fun right ->
              let left_snapshot = Source.of_string left in
              let right_snapshot = Source.of_string right in
              for left_start = -1 to String.length left + 1 do
                for right_start = -1 to String.length right + 1 do
                  for length = -1 to 6 do
                    let expected =
                      match
                        ( reference_slice left ~start:left_start ~length,
                          reference_slice right ~start:right_start ~length )
                      with
                      | Some left, Some right -> String.equal left right
                      | _ -> false
                    in
                    let actual =
                      Source.equal_slice left_snapshot ~start:left_start
                        right_snapshot ~other_start:right_start ~length
                    in
                    if actual <> expected then
                      failf
                        "slice equality disagrees: left=%S@%d right=%S@%d \
                         length=%d"
                        left left_start right right_start length
                  done
                done
              done)
            [ ""; "a"; "aba"; "\000\255"; "λ" ])
        [ ""; "a"; "aba"; "\000\255"; "λ" ]);
  it "should detect differing bytes at every word alignment and tail length"
    (fun () ->
      for start = 0 to 7 do
        for other_start = 0 to 7 do
          for length = 0 to 33 do
            let selected =
              String.init length (fun index -> Char.chr (index * 7))
            in
            let left =
              Source.of_string (String.make start 'a' ^ selected ^ "x")
            in
            let right =
              Bytes.of_string (String.make other_start 'b' ^ selected ^ "y")
            in
            let matches other =
              Source.equal_slice left ~start (Source.of_string other)
                ~other_start ~length
            in
            let prefix other =
              Source.common_prefix left ~start (Source.of_string other)
                ~other_start ~length
            in
            require
              (matches (Bytes.to_string right))
              "equal unaligned ranges differ";
            assert_eq ~expected:length (prefix (Bytes.to_string right));
            for index = 0 to length - 1 do
              let at = other_start + index in
              let original = Bytes.get right at in
              Bytes.set right at (Char.chr (Char.code original lxor 1));
              require
                (not (matches (Bytes.to_string right)))
                "a differing byte did not change equality";
              assert_eq ~expected:index (prefix (Bytes.to_string right));
              Bytes.set right at original
            done
          done
        done
      done);
  it "should ensure that overflowing ranges are rejected" (fun () ->
      let snapshot = Source.of_string "abc" in
      List.iter
        (fun (start, removed) ->
          assert_eq ~expected:None
            (Source.slice snapshot ~start ~length:removed);
          require
            (not
               (Source.equal_slice snapshot ~start snapshot ~other_start:0
                  ~length:removed))
            "an overflowing comparison range was accepted";
          assert_eq ~expected:(-1)
            (Source.common_prefix snapshot ~start snapshot ~other_start:0
               ~length:removed);
          match Source.replace snapshot ~start ~removed ~inserted:"" with
          | Error Source.Invalid_range -> ()
          | _ ->
              failf "overflowing range accepted: start=%d removed=%d" start
                removed)
        [ (max_int, 1); (1, max_int); (min_int, 0); (0, min_int) ])
