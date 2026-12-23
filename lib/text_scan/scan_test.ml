let describe, equal_int, raises = Test.(describe, equal_int, raises)
let failf, require = Test.(failf, require)

let () =
  describe "scan" @@ fun it ->
  let reference source needle ~start ~length =
    let limit = start + length in
    match String.index_from_opt source start needle with
    | Some position when position < limit -> position
    | _ -> limit
  in

  let compare_searches source needle ~start ~length =
    let expected = reference source needle ~start ~length in
    List.iter
      (fun (name, search) ->
        let actual = search source needle ~start ~length in
        if actual <> expected then
          failf
            "%s: source=%S needle=%C start=%d length=%d expected=%d actual=%d"
            name source needle start length expected actual)
      [ ("scalar", Scan.scalar); ("SWAR", Scan.swar) ]
  in
  it
    "should ensure that every byte, lane, and subrange agrees with an \
     independent reference" (fun () ->
      for needle = 0 to 255 do
        for position = 0 to 20 do
          let source = Bytes.make 21 (Char.chr ((needle + 1) mod 256)) in
          Bytes.set source position (Char.chr needle);
          let source = Bytes.to_string source in
          for start = 0 to 21 do
            for length = 0 to 21 - start do
              compare_searches source (Char.chr needle) ~start ~length
            done
          done
        done
      done);
  it "should ensure that 20,000 seeded random ranges agree with the reference"
    (fun () ->
      let random = Random.State.make [| 0x41; 0x80; 0xff |] in
      for _ = 1 to 20000 do
        let size = Random.State.int random 256 in
        let source =
          String.init size (fun _ -> Char.chr (Random.State.int random 256))
        in
        let start = Random.State.int random (size + 1) in
        let length = Random.State.int random (size - start + 1) in
        compare_searches source
          (Char.chr (Random.State.int random 256))
          ~start ~length
      done);
  it "should ensure that empty and absent ranges return the range end"
    (fun () ->
      List.iter
        (fun search ->
          equal_int ~expected:0 (search "" 'a' ~start:0 ~length:0);
          equal_int ~expected:2 (search "baab" 'a' ~start:2 ~length:0);
          equal_int ~expected:2 (search "bbab" 'a' ~start:0 ~length:2);
          equal_int ~expected:4 (search "bbbb" 'a' ~start:1 ~length:3))
        [ Scan.scalar; Scan.swar ]);
  it "should find the first of two bytes in every alignment" (fun () ->
      for left = 0 to 16 do
        for right = 0 to 16 do
          let source = Bytes.make 17 '\xff' in
          Bytes.set source left '\r';
          Bytes.set source right '\n';
          let source = Bytes.to_string source in
          for start = 0 to 17 do
            for length = 0 to 17 - start do
              List.iter
                (fun (first, second) ->
                  equal_int
                    ~expected:
                      (min
                         (reference source first ~start ~length)
                         (reference source second ~start ~length))
                    (Scan.either source first second ~start ~length))
                [ ('\r', '\n'); ('\n', '\r'); ('\r', '\r') ]
            done
          done
        done
      done);
  it "should stop printable ASCII runs at each exceptional byte and lane"
    (fun () ->
      for code = 0 to 255 do
        let byte = Char.chr code in
        for lane = 0 to 16 do
          let source =
            String.init 21 (fun position ->
                if position = lane then byte else 'x')
          in
          for start = 0 to lane do
            for stop = start to 21 do
              let expected =
                if
                  lane < stop
                  && (code < 32 || code >= 127 || byte = '"' || byte = '\\')
                then lane
                else stop
              in
              equal_int ~expected
                (Scan.printable_ascii source ~start ~stop ~first:'"'
                   ~second:'\\')
            done
          done
        done
      done);
  it "should preserve the first exception across adjacent word lanes" (fun () ->
      let ordinary code =
        code >= 32 && code < 127 && code <> 34 && code <> 92
      in
      List.iter
        (fun lane ->
          let source = Bytes.make 17 'a' in
          for left = 0 to 255 do
            Bytes.set source lane (Char.chr left);
            for right = 0 to 255 do
              Bytes.set source (lane + 1) (Char.chr right);
              let expected =
                if not (ordinary left) then lane
                else if not (ordinary right) then lane + 1
                else 17
              in
              equal_int ~expected
                (Scan.printable_ascii (Bytes.to_string source) ~start:0 ~stop:17
                   ~first:'"' ~second:'\\')
            done
          done)
        [ 6; 7; 14 ]);
  it "should ensure that invalid ranges are rejected" (fun () ->
      List.iter
        (fun search ->
          List.iter
            (fun (start, length) ->
              (* The range check rejects it, before any byte is read. *)
              raises ~expected:"Scan: invalid byte range"
                ~matches:(function
                  | Invalid_argument message ->
                      String.equal message "Scan: invalid byte range"
                  | _ -> false)
                (fun () -> ignore (search "abc" 'a' ~start ~length)))
            [
              (-1, 0);
              (0, -1);
              (4, 0);
              (1, 3);
              (3, 1);
              (1, max_int);
              (max_int, 0);
              (min_int, 0);
              (0, min_int);
            ])
        [
          Scan.scalar;
          Scan.swar;
          (fun source byte ~start ~length ->
            Scan.either source byte '\n' ~start ~length);
        ]);
  it "should reject every invalid printable range before loading bytes"
    (fun () ->
      List.iter
        (fun (start, stop) ->
          raises ~expected:"Scan: invalid byte range"
            ~matches:(function
              | Invalid_argument message ->
                  String.equal message "Scan: invalid byte range"
              | _ -> false)
            (fun () ->
              ignore
                (Scan.printable_ascii "abc" ~start ~stop ~first:'"' ~second:'\\')))
        [ (-1, 0); (1, 0); (0, 4); (max_int, max_int) ]);
  it "should find a fragment exactly where a naive search does" (fun () ->
      let naive text fragment =
        let length = String.length fragment in
        List.exists
          (fun start -> String.sub text start length = fragment)
          (List.init (max 0 (String.length text - length + 1)) Fun.id)
      in
      let rec words length =
        if length = 0 then [ "" ]
        else
          List.concat_map
            (fun word -> [ word ^ "a"; word ^ "b" ])
            (words (length - 1))
      in
      let up_to length =
        List.concat_map words (List.init (length + 1) Fun.id)
      in
      List.iter
        (fun text ->
          List.iter
            (fun fragment ->
              require
                (Scan.contains text fragment = naive text fragment)
                (Printf.sprintf "%S in %S" fragment text))
            (up_to 4))
        (up_to 10))
