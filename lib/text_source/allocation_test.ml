let describe, measure_allocation = Test.(describe, measure_allocation)

let () =
  describe "agx-text-source allocation" @@ fun it ->
  let iterations = 100000 in
  it "should wrap and inspect a snapshot without allocating" (fun () ->
      let[@inline never] [@zero_alloc strict] inspect text =
        let source = Source.of_string text in
        if Source.bytes source == text then Source.length source else -1
      in
      let text = String.init 256 Char.chr in
      measure_allocation "source_snapshot_access" ~iterations
        ~expected:(iterations * String.length text)
        (fun () ->
          let checksum = ref 0 in
          for _ = 1 to iterations do
            checksum := !checksum + inspect text
          done;
          !checksum));
  (* Keep calls observable so the compiler cannot fold away the measured work. *)
  let[@inline never] compare_sources left right =
    Source.equal_slice left ~start:0 right ~other_start:0 ~length:32
  in
  it "should ensure that source comparison has no per operation allocation"
    (fun () ->
      let left = Source.of_string (String.make 32 'x') in
      let right = Source.of_string (String.make 32 'x') in
      measure_allocation "source_slice_comparison" ~iterations
        ~expected:iterations (fun () ->
          let checksum = ref 0 in
          for _ = 1 to iterations do
            if compare_sources left right then incr checksum
          done;
          !checksum))
