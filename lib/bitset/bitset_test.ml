let describe, require, equal_int = Test.(describe, require, equal_int)

let invalid_argument, measure_allocation =
  Test.(invalid_argument, measure_allocation)

let () =
  describe "bitset" @@ fun it ->
  it "should create an empty set with its exact logical capacity" (fun () ->
      List.iter
        (fun capacity ->
          let set = Bitset.create ~capacity in
          equal_int ~expected:capacity (Bitset.capacity set);
          require (Bitset.is_empty set) "fresh set contains a bit";
          for index = 0 to capacity - 1 do
            require (not (Bitset.contains set index)) "fresh bit is set"
          done;
          Bitset.clear set;
          require (Bitset.is_empty set) "clear changed an empty set")
        [ 0; 1; 63; 64; 65; 127; 128; 129 ]);
  it "should set and remove each word lane without touching other bits"
    (fun () ->
      let capacity = 193 in
      let set = Bitset.create ~capacity in
      for index = 0 to capacity - 1 do
        Bitset.insert set index;
        Bitset.insert set index;
        require (not (Bitset.is_empty set)) "a present bit was missed";
        for other = 0 to capacity - 1 do
          require
            (Bitset.contains set other = (index = other))
            "a different lane changed"
        done;
        require (Bitset.remove set index) "first removal missed a bit";
        require (not (Bitset.remove set index)) "bit survived removal";
        require (Bitset.is_empty set) "removal left a bit behind"
      done);
  it "should reject invalid mutations before changing any set bit" (fun () ->
      invalid_argument (fun () -> ignore (Bitset.create ~capacity:(-1)));
      invalid_argument (fun () -> ignore (Bitset.create ~capacity:max_int));
      List.iter
        (fun capacity ->
          let set = Bitset.create ~capacity in
          if capacity > 0 then Bitset.insert set (capacity - 1);
          List.iter
            (fun index ->
              require (not (Bitset.contains set index)) "invalid bit is present";
              invalid_argument (fun () -> Bitset.insert set index);
              invalid_argument (fun () -> ignore (Bitset.remove set index)))
            [ min_int; -1; capacity; capacity + 1; max_int ];
          if capacity > 0 then
            require
              (Bitset.remove set (capacity - 1))
              "invalid write removed the last bit";
          require (Bitset.is_empty set) "invalid write installed a bit")
        [ 0; 63; 64; 65 ]);
  it "should refuse exactly the sets whose words exceed the byte limit"
    (fun () ->
      (* bitset.agda proves storage-fits and storage-exceeds: the test
         words > max_string_length / 8 refuses exactly the sizes whose
         storage would not fit. One word past the limit is refused before
         any allocation. *)
      let words = Sys.max_string_length / 8 in
      require (words * 8 <= Sys.max_string_length) "the limit does not fit";
      require
        ((words + 1) * 8 > Sys.max_string_length)
        "one more word still fits";
      invalid_argument (fun () ->
          ignore (Bitset.create ~capacity:((words * 64) + 1))));
  it "should see a single bit in any word and lane as nonempty" (fun () ->
      (* bitset.agda proves is-empty-words: the word scan of is_empty is the
         lane test, wherever the word boundaries fall, because the padding
         after the last lane stays zero. *)
      List.iter
        (fun capacity ->
          let set = Bitset.create ~capacity in
          for index = 0 to capacity - 1 do
            Bitset.insert set index;
            require (not (Bitset.is_empty set)) "a set bit was not seen";
            require (Bitset.remove set index) "the bit was not set";
            require (Bitset.is_empty set) "a removed bit was seen"
          done)
        [ 1; 63; 64; 65; 127; 128; 129; 200 ]);
  it "should agree with a boolean array through mixed updates and clears"
    (fun () ->
      let random = Random.State.make [| 0x63; 0x64 |] in
      List.iter
        (fun capacity ->
          let set = Bitset.create ~capacity in
          let expected = Array.make capacity false in
          for _ = 1 to 2000 do
            let index = Random.State.int random capacity in
            (match Random.State.int random 100 with
            | 0 ->
                Bitset.clear set;
                Array.fill expected 0 capacity false
            | change when change land 1 = 0 ->
                Bitset.insert set index;
                expected.(index) <- true
            | _ ->
                require
                  (Bitset.remove set index = expected.(index))
                  "removal reported a different previous value";
                expected.(index) <- false);
            Array.iteri
              (fun index present ->
                require
                  (Bitset.contains set index = present)
                  "membership differs")
              expected;
            require
              (Bitset.is_empty set = not (Array.exists Fun.id expected))
              "empty-set test differs"
          done)
        [ 1; 63; 64; 65; 129 ]);
  it "should allocate nothing per operation after construction" (fun () ->
      let set = Bitset.create ~capacity:129 in
      let iterations = 100_000 in
      measure_allocation "bitset_updates" ~iterations ~expected:(iterations * 3)
        (fun () ->
          let mutable checksum = 0 in
          for _ = 1 to iterations do
            Bitset.insert set 63;
            Bitset.insert set 128;
            if Bitset.contains set 128 then checksum <- checksum + 1;
            if Bitset.remove set 63 then checksum <- checksum + 1;
            Bitset.clear set;
            if Bitset.is_empty set then checksum <- checksum + 1
          done;
          checksum))
