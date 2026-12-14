let built = function
  | Ok table -> table
  | Error (Static_map.Duplicate key) -> Test.failf "duplicate key %S" key
  | Error Too_many_keys -> Test.fail "too many keys"
  | Error Key_too_long -> Test.fail "key too long"
  | Error Too_many_key_bytes -> Test.fail "too many key bytes"
  | Error Search_exhausted -> Test.fail "placement search exhausted"

let () =
  Test.describe "agx-static-map" @@ fun it ->
  it "should distinguish an empty table from a table with an empty key"
    (fun () ->
      let empty = Static_map.build [||] |> built in
      let singleton = Static_map.build [| ("", 9) |] |> built in
      Test.equal_int ~expected:0 (Static_map.length empty);
      Test.equal_int ~expected:1 (Static_map.length singleton);
      Test.assert_eq ~expected:None (Static_map.find empty "");
      Test.assert_eq ~expected:(Some 9)
        (Static_map.find_slice singleton "data" ~start:4 ~length:0));
  it "should return mapped values from borrowed ranges of arbitrary bytes"
    (fun () ->
      let first = String.make 8 '\000' in
      let second = "\001\000\000\000\000\000\000\128" in
      let values = [| (first, 10); (second, 20); ("λ\255\000", 30) |] in
      let table = Static_map.build values |> built in
      Array.iter
        (fun (key, value) ->
          let source = "[[" ^ key ^ "]]" in
          Test.assert_eq ~expected:(Some value)
            (Static_map.find_slice table source ~start:2
               ~length:(String.length key)))
        values);
  it "should reject nonmembers even when every lookup addresses the same slot"
    (fun () ->
      let key = String.make 19 'a' in
      let table = Static_map.build_set [| key |] |> built in
      Test.require (Static_map.mem table key) "the only key is missing";
      for offset = 0 to String.length key - 1 do
        let different =
          String.init (String.length key) (fun index ->
              if offset = index then 'b' else 'a')
        in
        Test.require
          (not (Static_map.mem table different))
          (Printf.sprintf "mismatch at byte %d was accepted" offset)
      done;
      Test.require
        (not (Static_map.mem table (String.sub key 0 18)))
        "prefix accepted";
      Test.require (not (Static_map.mem table (key ^ "a"))) "extension accepted");
  it "should reject signed and overflowing byte ranges" (fun () ->
      let table = Static_map.build_set [| "a" |] |> built in
      List.iter
        (fun (start, length) ->
          Test.require
            (not (Static_map.mem_slice table "a" ~start ~length))
            (Printf.sprintf "accepted range (%d, %d)" start length))
        [
          (-1, 1);
          (0, -1);
          (1, 1);
          (2, 0);
          (max_int, 1);
          (0, max_int);
          (min_int, min_int);
        ]);
  it "should build a large static map without reordering the input" (fun () ->
      let entries =
        Array.init 8192 (fun index ->
            ( Printf.sprintf "Agda.Builtin.Example.Name-%04d" (8191 - index),
              index ))
      in
      let table = Static_map.build entries |> built in
      Test.equal_int ~expected:8192 (Static_map.length table);
      Array.iteri
        (fun index (key, value) ->
          Test.equal_int ~expected:index value;
          Test.assert_eq ~expected:(Some value) (Static_map.find table key))
        entries;
      Test.require
        (not (Static_map.mem table "Agda.Builtin.Example.Name-8192"))
        "false hit");
  it "should find every member of tables of each size up to 300" (fun () ->
      (* Indirect evidence for `serial-seek-agrees` in static_map.agda:
         rejected displacements leave stale marks behind, and later attempts
         must still place each key where lookup finds it. *)
      for size = 1 to 300 do
        let entries =
          Array.init size (fun index -> (Printf.sprintf "k%d" index, index))
        in
        let table = Static_map.build entries |> built in
        Array.iter
          (fun (key, value) ->
            Test.assert_eq ~expected:(Some value) (Static_map.find table key))
          entries;
        Test.require
          (not (Static_map.mem table (Printf.sprintf "k%d" size)))
          "false hit"
      done);
  it "should preserve every mapping when placement retries with a new seed"
    (fun () ->
      let check first count =
        let key i = "k" ^ Int.to_string (first + i) in
        let entries = Array.init count (fun i -> (key i, i)) in
        let table = Static_map.build entries |> built in
        Array.iter
          (fun (key, value) ->
            Test.assert_eq ~expected:(Some value) (Static_map.find table key))
          entries;
        Test.assert_eq ~expected:None (Static_map.find table (key (-1)));
        Test.assert_eq ~expected:None (Static_map.find table (key count))
      in
      (* On retry the same bucket gets new links, a singleton becomes empty,
         and seven previously occupied slots must be cleared, respectively. *)
      check 4234 2;
      check 1751 6;
      check 1081 12);
  it "should keep masked buckets and shifted slots below their table sizes"
    (fun () ->
      (* Conformance with `masked-below` and `shifted-below` in
         static_map.agda, at every width whose size is a positive int. *)
      let words =
        [ 0; 1; -1; 2; -2; min_int; max_int; 0x5555_5555_5555_5555 ]
        @ List.init 63 (fun shift -> 1 lsl shift)
        @ List.init 63 (fun shift -> -1 lsl shift)
      in
      for width = 0 to Sys.int_size - 2 do
        let size = 1 lsl width in
        List.iter
          (fun word ->
            let bucket = word land (size - 1) in
            let slot = word lsr (Sys.int_size - width) in
            Test.require
              (0 <= bucket && bucket < size)
              "bucket outside the table";
            Test.require (0 <= slot && slot < size) "slot outside the table")
          words
      done);
  it "should mix bucket fingerprints without losing bits" (fun () ->
      (* Conformance with `unmix-mix` in static_map.agda: the mixing step of
         `bucket_index` is inverted by y lxor (y lsr h) lxor (y lsr 2h). *)
      let half = Sys.int_size / 2 in
      let mix word = word lxor (word lsr half) in
      let unmix mixed =
        mixed lxor (mixed lsr half) lxor (mixed lsr (half + half))
      in
      let words =
        [ 0; 1; -1; 2; -2; min_int; max_int; 0x5555_5555_5555_5555 ]
        @ List.init 63 (fun shift -> 1 lsl shift)
        @ List.init 63 (fun shift -> -1 lsl shift)
      in
      List.iter
        (fun word -> Test.assert_eq ~expected:word (unmix (mix word)))
        words);
  it "should reject duplicates independently of their values" (fun () ->
      Test.assert_eq ~expected:(Error (Static_map.Duplicate "same"))
        (Static_map.build [| ("z", 0); ("same", 1); ("same", 2) |]);
      Test.assert_eq ~expected:(Error (Static_map.Duplicate ""))
        (Static_map.build_set [| ""; "z"; "" |]);
      Test.assert_eq ~expected:(Error (Static_map.Duplicate "z"))
        (Static_map.build_set ~max_probes:0 [| "z"; "a"; "z" |]));
  it "should accept both input limits together and reject one extra byte"
    (fun () ->
      (* 32,768 distinct 32-byte keys exactly fill the 1 MiB budget. *)
      let keys = Array.init 32_768 (Printf.sprintf "%032d") in
      let table = Static_map.build_set ~max_probes:1_048_576 keys |> built in
      Test.equal_int ~expected:32_768 (Static_map.length table);
      let last = Array.length keys - 1 in
      let original = keys.(last) in
      keys.(last) <- original ^ "x";
      Test.assert_eq ~expected:(Error Static_map.Too_many_key_bytes)
        (Static_map.build_set keys);
      Test.require (Static_map.mem table original) "the published key changed";
      Test.require
        (not (Static_map.mem table keys.(last)))
        "the extra byte was ignored");
  it "should report refusals in the order of the admission checks" (fun () ->
      (* static_map.agda models admit: the key count first, then each key in
         input order against its own limit and then the total, and the
         duplicate scan last. *)
      let longest = String.make 4096 'x' in
      Test.assert_eq ~expected:(Error Static_map.Too_many_keys)
        (Static_map.build_set (Array.make 32_769 (longest ^ "y")));
      Test.assert_eq ~expected:(Error Static_map.Key_too_long)
        (Static_map.build_set [| "same"; "same"; longest ^ "y" |]);
      (* A long key after the total is reached is still a long key. *)
      Test.assert_eq ~expected:(Error Static_map.Key_too_long)
        (Static_map.build_set
           (Array.append (Array.make 256 longest) [| longest ^ "y" |]));
      Test.assert_eq ~expected:(Error Static_map.Too_many_key_bytes)
        (Static_map.build_set
           (Array.append (Array.make 256 longest) [| "a"; longest ^ "y" |]));
      Test.assert_eq ~expected:(Error (Static_map.Duplicate "same"))
        (Static_map.build_set [| "same"; longest; "same" |]));
  it "should succeed exactly from the probe count the search needs" (fun () ->
      (* static_map.agda proves Probes.run-exact: the outcome depends only on
         whether the budget covers the tests the unbounded search makes, and
         every sufficient budget yields a table holding every member. *)
      let keys = Array.init 40 (Printf.sprintf "key-%d") in
      let attempt max_probes = Static_map.build_set ~max_probes keys in
      let rec least budget =
        match attempt budget with
        | Ok _ -> budget
        | Error Static_map.Search_exhausted -> least (budget + 1)
        | Error _ -> Test.fail "unexpected refusal"
      in
      let needed = least 0 in
      Test.require (needed > 0) "a shared bucket needed no probe";
      for budget = 0 to needed - 1 do
        Test.assert_eq ~expected:(Error Static_map.Search_exhausted)
          (Result.map ignore (attempt budget))
      done;
      for budget = needed to needed + 64 do
        let table = attempt budget |> built in
        Array.iter
          (fun key ->
            Test.require (Static_map.mem table key) "a member was lost")
          keys
      done);
  it "should find a duplicate whatever the input order" (fun () ->
      (* static_map.agda proves admit-input-sound and admit-input-complete:
         distinctness does not depend on the order, so sorting only puts
         duplicates side by side. *)
      let rec permutations = function
        | [] -> [ [] ]
        | keys ->
            List.concat_map
              (fun key ->
                List.map
                  (fun rest -> key :: rest)
                  (permutations (List.filter (( <> ) key) keys)))
              keys
      in
      List.iter
        (fun order ->
          let keys = Array.of_list ("b" :: order) in
          Test.assert_eq ~expected:(Error (Static_map.Duplicate "b"))
            (Result.map ignore (Static_map.build_set keys));
          Test.require
            (Result.is_ok (Static_map.build_set (Array.of_list order)))
            "distinct keys were refused")
        (permutations [ "a"; "b"; "c"; "d" ]));
  it "should charge every placement probe in a two-key bucket" (fun () ->
      (* Both keys share the only bucket. A displacement must fit both. *)
      Test.assert_eq ~expected:(Error Static_map.Search_exhausted)
        (Static_map.build ~max_probes:1 [| ("one", 1); ("two", 2) |]));
  it "should enforce input and placement budgets" (fun () ->
      let longest = String.make 4096 'x' in
      let table = Static_map.build_set [| longest |] |> built in
      Test.require (Static_map.mem table longest) "maximum-size key was lost";
      Test.assert_eq ~expected:(Error Static_map.Key_too_long)
        (Static_map.build_set [| longest ^ "y" |]);
      Test.assert_eq ~expected:(Error Static_map.Too_many_key_bytes)
        (Static_map.build_set (Array.make 257 longest));
      Test.assert_eq ~expected:(Error Static_map.Too_many_keys)
        (Static_map.build_set (Array.make 32_769 "k"));
      Test.assert_eq ~expected:(Error Static_map.Search_exhausted)
        (Static_map.build_set ~max_probes:0 [| "one"; "two" |]);
      Test.require
        (Static_map.mem
           (Static_map.build_set ~max_probes:0 [| "one" |] |> built)
           "one")
        "a singleton did not need a placement probe";
      Test.invalid_argument (fun () ->
          ignore (Static_map.build_set ~max_probes:(-1) [||]));
      Test.invalid_argument (fun () ->
          ignore (Static_map.build ~max_probes:(-1) [||]));
      Test.invalid_argument (fun () ->
          ignore (Static_map.build_set ~max_probes:1_048_577 [||])));
  it "should allocate no heap storage for repeated hits or misses" (fun () ->
      let table =
        Static_map.build [| ("first", 1); ("second", 2); ("third", 3) |]
        |> built |> Sys.opaque_identity
      in
      let source = Sys.opaque_identity "prefixsecond-suffix" in
      Test.measure_allocation "PHF borrowed hit and miss" ~iterations:10_000
        ~expected:20_000 (fun () ->
          let mutable checksum = 0 in
          for _ = 1 to 10_000 do
            match Static_map.find_slice table source ~start:6 ~length:6 with
            | Some value
              when not (Static_map.mem_slice table source ~start:7 ~length:6) ->
                checksum <- checksum + value
            | _ -> ()
          done;
          checksum))
